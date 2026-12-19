# CSL-OSL in Lean

The current language is **`CSL.Cmd`**, a sequential command language
with read-only expressions and **nonempty groups of heaps** as contracts.
It has no runtime binders or variable store. Data that survive a command
boundary live in the heap. The earlier value-returning model remains
available for comparison and for proofs used by the command model.

## Reproduce the checks

Use Lean **4.35.0**, Lake and a POSIX shell. The toolchain is pinned in
[lean-toolchain](lean-toolchain). There are no external Lake dependencies.
With the pinned toolchain installed, run both commands from the repository root.

```sh
lake build
sh verify.sh
```

The second command copies only the Lean sources and build metadata into a new
temporary directory, checks the compiler version, builds with warnings as errors,
runs `leanchecker` on `CSL`, and executes [Audit.lean](Audit.lean).
The audit traverses the project declarations in the import closure, including
private declarations. It rejects dependencies on axioms outside
`propext`, `Classical.choice` and `Quot.sound`. The script checks that every
source module under `CSL/` occurs in the import closure.
[CI](.github/workflows/lean.yml) runs the same script on Linux.

## Heap commands

A [command](CSL/Command.lean) maps a heap to a collection of heaps
under a fixed allocator. Data crossing a command boundary reside in
the heap. The [source interface](CSL/CommandSource.lean) declares
address parameters before building the command. A caller supplies
their identities when instantiating it. They are neither a variable
store nor a source of implicit values at a sequencing boundary.

```lean
import CSL.CommandArithmetic
open CSL CSL.Cmd

noncomputable def twiceAt {Loc : Type} [InfiniteLoc Loc] (port : Fin 1 → Loc) : Cmd Loc :=
  let p := Value.loc (port 0)
  [cmd| **p := **p + **p]

example {Loc : Type} [InfiniteLoc Loc] : Source (twiceAt (Loc := Loc)) := by
  cmd_source
```

Only the entry cell is named. Its contents supply the second address,
which can differ across heaps. Neither read needs a second copy of a
cell. [Examples](CSL/CommandArithmetic.lean) include aliased loads, a
conditional with a potentially invalid unselected operand, and an
arithmetic expression on arbitrary correlated inputs.

* `Cmd.Source` and `Cmd.Operand` require a common construction across
  **all** instantiations. The [notation](CSL/CommandSyntax.lean) by
  itself expands to raw denotations. Literal values, including pairs,
  contain no addresses. Dynamic pointers can be obtained from cells or
  by allocating into a slot. An [empty interface](CSL/CommandEntry.lean)
  cannot inspect or change a heap. The `cmd_source` tactic builds
  the ordinary constructor proof. Failure of the tactic alone proves
  nothing about expressibility. A library's `Source.reindex` proof
  can connect its ports to a larger client without inspecting addresses.
* `Cmd.Program` and `Cmd.ReadOnly` suffice to prove locality. Their
  unrestricted literal families can encode [lookup tables](CSL/CommandOpacity.lean).
  A source construction gives these proofs for every instantiation.
  [Renaming](CSL/CommandRenaming.lean) transports ports, heap and
  allocator together under [any address bijection](CSL/CommandPermutation.lean).
  Faults and the entire set of results are preserved. The allocator
  alone need not be invariant. [Contracts](CSL/CommandTransport.lean)
  transfer when both assertions move with the heaps. Two finite wirings
  match by a bijection exactly when they have the same aliasing.
* [Operands](CSL/CommandRead.lean) are deterministic partial functions
  on one old heap. The [store rule](CSL/CommandUpdate.lean) checks
  safety for every input and computes the complete image for any
  context assertion. Ordinary separation and the separating implication
  suffice to restore the old cell when computing that image.
* [Client constructions](CSL/CommandClients.lean) cover allocation,
  retry, copying, comparison, loops and an unbounded numeric choice.
  [The copy test](CSL/CommandCells.lean) retains both equal pairs
  through the comparison. [Triple](CSL/Triple.lean) and the
  [structural rules](CSL/Rules.lean) work on both state spaces.

[Allocation](CSL/CommandAllocation.lean) writes the fresh pointer to an
existing slot. For `*p := alloc(*p)` the new cell contains the old value
of that slot. A missing slot faults. A single allocation policy already
suffices to prevent a common product with some backgrounds.

[Simulation](CSL/CommandLocal.lean) and [frame rules](CSL/CommandFrame.lean)
use a unit embedding for proofs. No command has a hidden return register.
This language has its own storage costs. Introducing extra cells can
change allocation behavior.

For [read-only expressions](CSL/CommandReachable.lean), the usable
addresses are exactly the entries followed by zero or more loads of a
pointer. The last address can be dangling. The command language can
copy and compare whole pairs but has no projection on runtime pairs.

When does framing preserve the whole outcome **even on a fault** for
all source commands? For disjoint heaps and a fixed policy the
[criterion](CSL/CommandIsolation.lean) is that no usable address is
owned by the frame. The local run uses the policy transformed by the
frame throughout. Freeing an address in the frame witnesses necessity.
Ordinary framing of a safe command does not require this condition.

### A one-slot client

Can an allocator affect a Boolean after all scratch cells are freed?
The [reuse test](CSL/CommandReuse.lean) starts with a single unit cell.
Its first allocation and release leave a pointer in the slot. The next
allocation saves that pointer in the temporary cell.

```text
*p := alloc(unit)
free(*p)
*p := alloc(*p)
if *p == **p then { free(*p); *p := true }
             else { free(*p); *p := false }
```

One fixed policy can reuse the address in exactly one of two background
heaps. No nonempty product with those backgrounds survives, even though
every source command satisfies the fault-preserving criterion there.

A [library rule](CSL/CommandSlot.lean) uses two ordinary specifications.
A call on the slot alone must return just the slot, at every old value.
On the client's group it must leave a common value there. Given ownership
of the slot, these contracts recover a full product for any functional
postcondition. For a specified literal answer, a
single assignment can replace the call before any suffix. [Clients and counterexamples](CSL/CommandSlotCases.lean)
cover live records, a lost allocation, and an auxiliary postcondition
that admits strictly nested groups.

### Other heap clients

[Comparing choices](CSL/CommandMatch.lean) proves all four cases of
two independent choices. For a question cell that may contain either bit,
at least one match is reachable. Keep the same background group across
branches. Allowing two witnesses in the intermediate assertion also admits
the two mismatches alone. The file proves both the weaker contract's
limitation and a branch-by-branch rule that preserves the common witness.

[Disposal](CSL/CommandRelease.lean) removes the pointee. A dangling
pointer in the slot can still prevent even a common product. Clearing
the slot restores an independent product. The exact disposal rule keeps
only those remainders that could coexist with the disposed cell.

[Retrying a library](CSL/CommandRequery.lean) restores the input heap
before calling the same implementation again. A single ordinary slot
contract suffices for the whole client to have a common successful result.
For the allocation-and-release implementation, no predicate of visible
heap groups suffices as a cut just after the first call. The only pointer
observation is equality. Other outcomes need not form a product.

[Read-only control](CSL/CommandControl.lean) uses a least fixed point.
A body invariant on which the guard stays true can be joined to a live
input group without changing its exits. [Examples](CSL/CommandLoops.lean)
verify countdowns with no common input bound, a busy wait with only
one returning input, and a failed guard after its cell is freed.

### Writing a command contract

Use `Cmd.Atom F` for the group of **all** heaps satisfying `F`,
`Upper (Cmd.Atom F)` for a nonempty subset, and
`Lower (Upper (Cmd.Atom F))` to require at least one match.
`Plus P Q` requires two nonempty contributions whose union is the result.
They may overlap. The source proof and the contract serve different purposes.

```lean
import CSL.CommandCells
open CSL CSL.Cmd

example {Loc : Type} [InfiniteLoc Loc] (p q x y : Value Loc) :
    Triple (Cmd.Atom (hsep (pt q y) (pt p x))) [cmd| *q := *p]
      (Cmd.Atom (hsep (pt q x) (pt p x))) := by
  apply Cmd.assign
  intro h m
  rw [hsep_comm] at m
  exact Cmd.load_cell m
```

The command input and output have no value component.
`Triple.bind` gives ordinary sequencing. It passes the complete
allocator-indexed family of intermediate executions to the continuation.
An empty result and an outcome containing a fault both fail a contract.
A group can make progress even when some inputs run forever.

### Posting approved payments

A [two-port library](CSL/CommandSettlement.lean) copies an integer amount
from the request cell `a` to a temporary record, returning its address
in the existing slot `p`. The caller keeps an approval flag `q` and owns
the ledger `r` **only on approval**. Both decisions occur.

```text
prepare(p, a)
if *q then *r := *r + **p else skip
free(*p)
*p := unit
```

The call denotes static wiring to a verified source library. The direct
implementation allocates from `*a`. The staged implementation first copies
`*a` into `*p`, then allocates from that slot. Under the same policy they
can receive different addresses.

[Reading the decision](CSL/CommandFiber.lean) recovers each complete
branch from the protected flag. A test that succeeds on the background
alone still succeeds after joining the library's output. No branch needs
an address common to both decisions. [Cell rules](CSL/CommandFootprint.lean)
let each heap expose its own pointer for cleanup.

[The counterexample](CSL/CommandSettlementCases.lean) uses a policy
that prefers the ledger address. When the ledger is absent that address
can be the temporary record. Even a common subproduct with the two
original backgrounds is impossible at the service boundary. After
cleanup the linked client has an exact result for each decision and
admits a full product with any independent caller frame.

[Checking the library once](CSL/CommandPortContracts.lean) at any two
distinct addresses suffices for every wiring. This proof must cover all
amounts and all allocator-indexed inputs. If the two ports coincide,
separation makes the precondition impossible. The two-decision batch
has an input exactly when all four client ports are distinct. Outside
such a precondition, even a one-cell program can observe a change in
aliasing by storing the result of comparing two ports.

### Where can a library be replaced?

[Preparation alone](CSL/CommandSettlementObservation.lean) has the
same ordinary triples for the two implementations, for **every** input
and output assertion. Staging changes the contents of an occupied cell
but leaves the set of free addresses intact. Each single invocation
can be matched using a suitable policy. A retry must keep its actual
policy. A caller can release the record, check its pointer against a
declared port, and request that address again after restoring the slot.
The direct version always has a successful path. One policy leaves
the staged version with only a negative answer.

[After settlement](CSL/CommandSettlementReplace.lean), either service
can be used before **any** suffix. For each amount, balance and approval
decision, the complete call agrees with an in-place update. This covers
batches with correlated requests and different private record groups.
The [local contract rules](CSL/CommandReplacement.lean) apply on
an owned footprint in each heap. A common exact local answer supports
replacement. An antichain of local answers suffices for product framing
of a single implementation.

### Passing an account address and choosing a provider

The [two-ledger client](CSL/CommandTwoLedgers.lean) installs a provider
bit in `s` and an account address in `d` together. Both ledger cells
exist. The request in `a` is approved (`*q` is true). The common
[terminal](CSL/CommandLedger.lean) has five static entries and reads
the account through `d`.

```text
choose({ *d := x; *s := true }, { *d := y; *s := false })
if *s then *p := alloc(*a)
      else { *p := *a; *p := alloc(*p) }
if *q then **d := **d + **p else skip
free(*p)
*p := unit
```

The exact two contributions preserve the chosen pairing and the
other account's balance. Both occur from the same input. An arbitrary
independent frame survives. The proof includes an input witness for
seven distinct entries. A separate [dispatch proof](CSL/CommandDispatch.lean)
posts a payment, flips a switch and cancels through the other provider.
After restoring the amount the whole sequence agrees with just the
switch update before any suffix.

[Forwarding](CSL/CommandForward.lean) needs no descriptor or ledger on
a decline. On approval with only the four other cells, a descriptor
entry different from the handle gives a fault even if the library puts
a temporary integer there. Aliasing the descriptor with the handle has
a different failure mode. The update succeeds on the scratch cell
and is erased by cleanup.

[Indirect linking](CSL/CommandIndirect.lean) works for any source
library when the caller's separate heap supplies all argument reads.
It constructs a single ordinary command for all such inputs and proves
agreement at each fixed policy, assuming local safety. This existence
proof includes loops and arbitrary nonempty choices. It adds neither
runtime code values nor a saved argument table. [Two writes](CSL/CommandIndirectCases.lean)
show why a correct first read alone cannot justify repeated reads.

### Redeeming a batch of vouchers

A caller supplies an empty head cell `t`, a count `n >= 0` in `p`, a
denomination `v` in `a`, approval in `q` and balance `k` in `r`.
Each voucher can be redeemed once or discarded. All these cells are
distinct. The [linked version](CSL/CommandVouchers.lean) first creates
one link per voucher. Once issuance finishes it reuses the count cell
to unlink nodes and to hold the payment service's temporary pointer.

```text
while 0 < *p do { *t := alloc(*t); *p := *p - 1 }
*p := unit
while *t != unit do {
  *p := *t; *t := **t; free(*p); *p := unit
  choose(settle(p,q,r,prepare), skip)
}
```

The [loop proof](CSL/CommandRedeem.lean) combines the complete
contributions of the two choices. The final balances are exactly
`k + j*v` for every integer `0 <= j <= n`. No node or temporary
payment cell remains. Both `t` and `p` contain unit. Equal balances may
coincide, so this contract does not count paths. The [source checks](CSL/CommandVoucherCases.lean)
include a preparation library with two allocation strategies and
a malformed chain. A self-link lets a skipped payment expose a
dangling head on the next iteration.

A [counter](CSL/CommandVoucherRun.lean) instead decrements `p` and
chooses between `*r := *r + *a` and `skip` at each step. It clears `p`
at the end. This implementation cannot lend its live count to a
service. On the same approved inputs the [replacement theorem](CSL/CommandVoucherPay.lean)
allows either implementation before **any** suffix. Counts, amounts,
balances and extra caller data can vary together across the group.
There is no uniform bound on the counts. The independent frame proof
uses exact answers per batch even if the public contract is weaker.

### Consuming invoices with different amounts

Each initial invoice has its own integer cell. The caller links a
[two-port library](CSL/CommandInvoices.lean) once per invoice, always
using the same ledger. The wiring is static. The amounts come from
the heap. Each call consumes its invoice, with both a credit and a
decline possible. The [implementations](CSL/CommandInvoiceServices.lean)
either read the amount directly or allocate a temporary copy using
the invoice cell itself as the output slot.

```text
*a := alloc(*a)
choose(*r := *r + **a, skip)
free(*a)
free(a)
```

The [ordinary frame](CSL/CommandFootprint.lean) distributes over
nonempty sums. Use it to carry the remaining records through both
contributions. The final ledger contains the initial balance plus
the sum of any subsequence of the amounts. Every such balance occurs.
[Reordering](CSL/CommandInvoiceOrder.lean) and replacing the library
together is valid before any suffix, even with correlated caller data.

[How many ports are needed?](CSL/CommandInvoicePorts.lean) For `n`
distinct invoices and a separate ledger, the exact contract needs
`n + 1` ports whenever an amount is nonzero. This includes cancelling
amounts such as `7` and `-7`. An upper bound alone needs just `n`.
Always discarding the invoices meets it, and is exact for all-zero
amounts. Both bounds are attained.

The [reason](CSL/CommandPayload.lean) depends on the layout. From a
fixed initial heap, each port reaches at most one terminal cell along
pointer-valued loads. Originally occupied unreachable cells cannot be
changed even by loops with allocation. This bound counts separately
stored non-pointer cells that can change on any normal exit. It does
not limit the length of a pointer chain or the amount of information
stored in a single integer.

### A deadline in the polling client

An invoice should be paid only on approval before a cutoff `L`.
The answer starts at unit and the retry count at zero.

```text
while *q == unit do
  choose(answer, *d := *d + 1)
if (if *d < L then *q else false) then credit(a,r) else free(a)
free(q)
free(d)
```

[Two polling services](CSL/CommandPoll.lean) allow every finite
delay and both decisions for positive `L`. One can answer either
way at every delay. The other approves exactly when the deadline
has passed or been reached. Their [marginal guarantees](CSL/CommandDeadline.lean)
agree. Only the first permits a timely approval.

With a [credit library](CSL/CommandInvoiceServices.lean) that consumes
the invoice, the [client](CSL/CommandPollPayment.lean) needs both
effective decisions to reach both balances for a nonzero amount.
Under the marginal guarantees, a single timely approval suffices
since a response at time `L` already forces the unpaid balance.
This [converse](CSL/CommandRequirement.lean) concerns the actual
prefix with caller resources present. The [source examples](CSL/CommandPollCases.lean)
include allocation, cleanup and an independent frame. For a zero
amount both contributions may be the same ledger.

The [round rule](CSL/CommandRounds.lean) demands a genuine exit and
retry contribution at each round. It places no bound on retries and
makes no fairness claim. A [one-cell example](CSL/CommandDelay.lean)
implements the unbounded choice of a natural number with a binary
choice in a loop. The equality includes faults at invalid slots.

### Removing a caller frame

When can a whole-client proof imply a standalone library requirement?
[Frame removal](CSL/CommandUnframe.lean) works for a source program if
a finite set contains all its ports and all addresses, including nested
or dangling pointers, in the heaps allowed at both contract boundaries.
The frame must have a model outside that set which cannot be extended
by adding cells while still satisfying the frame assertion. Other models
may have different contents. Temporary cells have no such restriction.

[Place](CSL/CommandPlacement.lean) the entire local address space
beside this model using an injection that fixes the boundary names.
The [source proof](CSL/CommandRenaming.lean) transports all outcomes,
including faults, under a corresponding policy. [Pulling back a
triple](CSL/CommandTransport.lean) moves each input heap together
with its original policy.

[Examples](CSL/CommandUnframeCases.lean) show how a second port or a
dangling pointer can detect the reserved address. Even a postcondition
invariant under all permutations can fail to reflect an injection.
A frame that accepts arbitrary extra cells can hide a leaked allocation.

### What must the polling service return?

The [exact local contract](CSL/CommandPollObservation.lean) can be
recovered from the two final balances for a nonzero amount. The poller
is a source program with only the two distinct ports for the answer
and retry count. Both ports are separate from the invoice and ledger.
The credit service satisfies its own contract. Starting at unit and
zero, the poller must leave exactly these two cells, the guard must
produce a Boolean, and both decisions must occur. A timely answer
must be Boolean. A late answer may have any content. The count must
be an integer. A nonnegative count is a separate protocol property.

The proof [inverts cleanup](CSL/CommandPollCleanup.lean) and
[recovers the guard](CSL/CommandPollReflection.lean) even when a late
answer contains pointers. A [timeout](CSL/CommandPollTimeout.lean)
can leave the answer at unit. A [cancellation](CSL/CommandPollCancel.lean)
can make both guard values available yet free the answer too early.
The caller then faults during cleanup.

[Deployment](CSL/CommandPollDeployment.lean) needs just one full client
triple with direct credit, amount one and initial balance zero, over
all allocator-indexed executions. It transfers to other distinct
wirings, new balances and amounts, and another correct credit service
at the same deadline. For a [range of deadlines](CSL/CommandPollRange.lean)
with the same poller, the two endpoint proofs suffice. For example, a
poller that either approves at time `s` or leaves an unanswered request
at time `t` meets the exact contract precisely for `s < L ≤ t`.

### Replacing the retry procedure

The [bounded poller](CSL/CommandPollBounded.lean) stops at counter
`T`. A whole round at `i < T` offers a retry and exactly the permitted
answers at that round, possibly none. This gives every permitted
answer at its actual counter value and the unanswered timeout at
`T`. The two-decision contract holds exactly when `L ≤ T` and an
approval is possible strictly before `L`.

In the [concrete replacement](CSL/CommandPollReplacement.lean) the
service can only tick until opening time `s`. Then it can approve or
tick. It never writes a refusal. For `s < L ≤ T`, the pending timeout
supplies the unpaid outcome. After cleanup the whole procedure with
staged credit can replace the unbounded poller with direct credit
before any further command. The caller must supply the four initial
cells. Amounts, balances and extra state may vary together. The
equality concerns complete outcomes under the original policy.
Intermediate records, timing and fairness are outside this conclusion.

### Sharing two work slots across an invoice batch

A polling call consumes the answer and counter. For another invoice
the caller needs them again. The [explicit implementation](CSL/CommandPollExpanded.lean)
uses the same two descriptor cells for every call.

```text
*q := alloc(*q)
*d := alloc(*d)
run the payment service through the pointers in q and d
*d := 0
*q := unit
```

The service reads the two pointers again at each use and frees the
working cells. Its code agrees with a direct call on every safe local
execution with those descriptors. The [one-port construction](CSL/CommandTemporary.lean)
also works for an arbitrary source library. Copying the initial value
is unrestricted. Resetting it requires a value available to the
caller, here a source literal. The [allocation rule](CSL/CommandWorkspace.lean)
uses a logical fresh address while keeping the continuation code fixed.
The contributions must be merged. A surviving pointer can still vary.

A [single batch proof](CSL/CommandInvoices.lean) allows a service to use
and return a working area described by any heap predicate. The untouched
invoices are framed separately. The proof uses the [composition law](CSL/CommandFootprint.lean)
for resource action. Taking the working area to be empty gives the
original invoice theorem.

For `s < L ≤ T`, the [managed batch](CSL/CommandPollBatch.lean) restores
both descriptors and realizes all sublist sums with an independent caller
frame. It can be exchanged for a plain batch before any suffix, even if
balances and caller data are correlated. The [port bound](CSL/CommandPollPorts.lean)
depends on the implementation. Immediately after both prescribed
allocations a successful change of balance and full cleanup require
at least `n+3` ports for `n` invoices. The code meets this bound.
The plain service needs only the `n+1` business ports and can leave
the two caller cells untouched.

### Keeping a joint contract across temporary storage

A [payment review](CSL/CommandReview.lean) may wait forever on an
unresolved request. Positive requests own a ledger. Rejections and
unresolved requests have already released it. The whole group must
produce both decisions. A group consisting entirely of pending requests
at a particular fresh address cannot supply its own progress proof.

```text
*q := alloc(*q)
while **q == unit do skip
**q := (0 < **q)
if **q then (free(*q); *q := true)
       else (free(*q); *q := false)
```

[Relocation](CSL/CommandRelocate.lean) applies the original contract once.
For each actual allocation, remove the descriptor from the policy and
exchange the original and temporary names. All other ports must initially
be occupied and distinct from the moved port. At entry and return, stored
pointers must denote occupied cells other than the original port. Heaps
can differ across executions. A separate cleanup proof reconstructs the
specified result. [Intake and settlement](CSL/CommandReviewClient.lean)
compose this review with a replaceable receipt library. Packaging intake
with review permits replacement before any further command.

[Copy-back](CSL/CommandCopyBack.lean) needs only two branches for flags.
A table of literals also works with arbitrary choice and silent mismatches.
An infinite table is a semantic construction. A second owned unit cell
works for arbitrary data. For the initial heap `p -> (d, unit), d -> unit`
with different keys, require the first step `*p := alloc(*p)`. Then
[exact restoration](CSL/CommandOpaqueExit.lean) by some source suffix is
possible precisely when the interface containing p also declares d.
Pairs cannot be projected. Extra vacant entries can stay
[unavailable](CSL/CommandVacant.lean) under a legal policy.

### Which requests must offer both decisions?

[Stamping](CSL/CommandReviewStamp.lean) relinquishes the ledger on
approval, clears the decision slot and stores the bit in a fresh receipt.
Both branches allocate on the same one-cell heap. The client asks whether
some address occurs with both bits in the result group.

Suppose the reviewer meets the three-state contract and the slot and
ledger are distinct. A [necessary and sufficient condition](CSL/CommandReviewRequirement.lean)
is an ordinary triple. On the positive-score input alone, the same
reviewer must still produce both decisions. To prove necessity, give the
other inputs a policy that never offers the missing ledger and uses a
different receipt address. A normal exit remains possible when a policy
offers additional choices. The reviewer may itself allocate.

[An optional veto](CSL/CommandReviewCases.lean) meets this condition.
Plain review fails it. Both give exactly the same visible decision group.
Consequently no assertion over just that intermediate heap group suffices
for a two-triple proof of the veto client's guarantee. Including intake
makes both providers sufficient. The result concerns this cut and this
particular client observation.

### When can every receipt carry both decisions?

[Publication](CSL/CommandReviewPublish.lean) copies the decision to a
caller slot t, then clears the receipt while keeping its handle. The two
regions now have [ordinary heap splits](CSL/CommandReceiptProduct.lean).
The caller can ask for one receipt with both statuses, or for the entire
output to be a product of blank receipts and the two status cells.

Take distinct review, ledger and status addresses. The reviewer obeys
the joint review contract and t is outside its declared interface.
Both client requirements have exact tests stated solely on the library.

* [Some receipt](CSL/CommandReviewCommon.lean) requires the positive-score
  input to produce both decisions.
* [Every receipt](CSL/CommandReviewLocal.lean) requires a test on any
  nonempty subset of the review group. Run `choose(review, skip)` and
  filter for the decision format. A nonempty slice must equal the entire
  decision set. The [extra branch](CSL/CommandOptional.lean) supplies
  progress in this test alone. It cannot contribute to the filtered set.

For the [full product](CSL/CommandReviewIncidence.lean), any occurrence
that returns must offer both decisions under its own policy. A legal
assignment of policies can isolate one of its addresses by avoiding that
address everywhere else. The [test with t present](CSL/CommandReviewTest.lean)
also applies when the library can name t. Pulling the test back to the
standalone library uses an injective address placement.

The [checked clients](CSL/CommandReviewProducts.lean) distinguish all
three levels. Plain review can miss a common receipt. A veto guarantees
one but can leave other receipts unmatched. Including intake guarantees
the whole product for any conforming reviewer. These are properties of
the final output. The code changes t, so t is a frame only during review.

### Can a library name the status cell?

If t is a declared input port, run the tests with the status slot
reserved. The [positive request test](CSL/CommandReviewSlot.lean)
and the [optional decision test](CSL/CommandReviewTest.lean) remain
necessary and sufficient with that reservation.

[Two reviewers](CSL/CommandReviewVariants.lean) meet the ordinary joint
contract. Each [compares a scratch address](CSL/CommandReviewName.lean)
with the extra port, releases the temporary cell and restores the
decision. Neither reads or writes through the extra port. In the
[installed client](CSL/CommandReviewReserved.lean), the extra cell is
occupied and cannot be offered. One reviewer agrees with the veto
before any suffix. The other guarantees the whole receipt product.
[Removing the cell](CSL/CommandReviewVacant.lean) lets a legal allocator
offer that address. The respective standalone tests then fail.

### Can the status slot still contain data from the previous request?

[One fixed initial value suffices](CSL/CommandSlotContents.lean) when
a local call is followed by an assignment to the slot from a defined
local expression. In the proof, each occurrence carries a policy adjusted
to the old contents. The rule supports arbitrary whole-group postconditions
through that write. Clearing the receipt after the write is safe too, so
[publication](CSL/CommandReviewReuse.lean) has the same public contracts
with a unit slot and with arbitrary old data correlated with the input.

A [retry](CSL/CommandReceiptRetry.lean) can expose the difference.
The caller releases the receipt and resets the slot to unit. If the
receipt had reused the ledger address it asks for another cell at the
restored allocation heap. A possible repeat is guaranteed only if the
reset [matches the initial value](CSL/CommandReceiptReset.lean).
There is no cut using only the visible heap group after publication.
[One additional write](CSL/CommandReceiptRepair.lean) after review and
before issuance restores the guarantee. This earlier cut uses the
reviewer's original contract.

The [three-way log](CSL/CommandReceiptLog.lean) distinguishes no attempt
from actual success and failure. All three can occur under one policy.
A [conditional postcondition](CSL/CommandReceiptEvidence.lean) requires
any nonempty group of attempted retries to contain a real success and
accounts for every live cell. The same initial-value criterion and the
same repair work for this stronger test.

### What must a reviewer return to a client with indirect status slots?

The [claim client](CSL/CommandClaim.lean) has three ports. A one-use
claim is named by `*q`, the registered ledger is at `r`, and `*d`
names a reusable status slot. Initially each claim owns its cell.
The set of possible claims can occupy every address except the
reserved descriptor. The proof exhibits an admissible installation
of this whole group and rules out every uniform choice of slot.

```text
if *q == r then *q := true
           else (free(*q); *q := false)
**d := unit
issue and publish through *d
release the receipt and log the result of a possible retry
```

The [actual suffix](CSL/CommandReceiptRoute.lean) re-reads the address
in `d` at each write. It guarantees a successful retry whenever a
retry occurred **at that destination**. [Input sum](CSL/CommandSlices.lean)
is applied after review, to exactly the destinations of returned
decisions. A destination with pending requests only may disappear.

The [standalone requirement](CSL/CommandLogRequirement.lean) is
safety, group progress and the following complete return layout.
A rejection owns just the false bit at `q`. An approval owns the
true bit at `q` and a cell at `r` with **any** contents. Both outcomes
need not occur. For distinct `q` and `r`, assume each admissible input
has a finite set of names covering these ports, the library ports,
all heap keys and all stored references, excluding `d`. The set can
vary per input. Then this requirement, the installed conditional
guarantee and [just cleaning up](CSL/CommandLogFootprint.lean)
to the three specified cells are equivalent. [Recovering the upper
bound](CSL/CommandBefore.lean) permits a different placement per input
and uses a single joint progress argument. A [dangling name](CSL/CommandLogPrivate.lean)
for `d` in the input can break the converse even for a one-port
library which never reads through that name.

### Who allocates and returns the slot?

The [managed client](CSL/CommandLogClient.lean) needs just the root
cell `d` beside the requests. It runs the preceding client between
`*d := alloc(unit)` and `free(*d); *d := unit`. The root may initially
contain different old data on different requests. The final heap
contains the log and the reset root. A retry still requires a genuine
success somewhere in the group. [Before cleanup](CSL/CommandLogProjection.lean)
that obligation can be checked separately for each destination.
[Readable events](CSL/CommandMarked.lean) connect the two contracts.

Resource action has two useful frame rules. Ordinary frame changes
the right-hand assertion. The [other rule](CSL/CommandResourceFrame.lean)
changes the left-hand heap predicate. For a constructed command `c`,

```text
{Upper F} c {Upper G}    iff    for every P,  {F • P} c {G • P}
```

Here `Upper F` bounds every heap by F. Ordinary frame supplies coverage,
then Focus preserves a witness for each member of the untouched group.
This allows the workspace to change as the command allocates or frees.
The untouched group may satisfy any joint assertion. An exact input
group alone cannot replace the upper-bound premise. A [waiting
caller](CSL/CommandResourceWait.lean) can disappear while another
caller returns.

### What does a final size check certify?

Test the managed client for safety, group progress, and exactly two
cells on every normal exit. The test does not name the two keys or
constrain their contents. With the same port and private-root hypotheses
as above, [this test](CSL/CommandManagedTest.lean) is equivalent to
the standalone release requirement on the reviewer. The initial root
may hold any value from a nonempty domain, even a single dangling
address. In the proof the smallest legal continuation already leaves
two cells. Ordinary frame preserves any surplus. The initial test group
can include requests that never return individually.

The [examples](CSL/CommandManagedCases.lean) include a reviewer that
rejects a claim but leaks the ledger. The log beside that extra cell
still satisfies its full contract, while the size test fails. Another
reviewer can pass the test without meeting its standalone contract
when the input contains a dangling name for the root. The test certifies
release obligations. It does not specify which requests deserve approval.

[Opening versus supplying a slot](CSL/CommandOpening.lean) is also
useful independently of this test. Given any standalone contract
`{P} k {Q}` for a constructed command, the following are equivalent
for **every** joint postcondition R.

```text
{ (d ↦ old) • P }  *d := alloc(w); k  { R }
{ (∃t. d ↦ t * t ↦ w) • P }       k  { R }
```

One can force the first offer separately for each supplied occurrence.
The new cell remains live beside the local call, keeping later queries
away from the initial heap. The proof preserves the complete outcome
and uses the triple once on the entire group. Without the standalone
premise, [immediate reuse](CSL/CommandOpeningReuse.lean) can invalidate
this replacement even when the root has the same value at both queries.

### Can the caller tell which decision was made?

The previous log records a retry. It can conceal a business error.
[Full outcome equality](CSL/CommandLogObservation.lean) holds at each
original input and policy for any two constructed reviewers satisfying
the per-input release contract. In particular the matching reviewer
and one that releases **every** claim and always refuses give exactly
the same final log. Per-input progress is used in this comparison.

The [decision log](CSL/CommandDecisionLog.lean) changes only the final
write in each arm. The branch reads a real Boolean from the heap.

```text
*d := alloc(unit)
review
if *q then (run log; free(*d); *d := true)
      else (run log; free(*d); *d := false)
```

The two branches run the same logging code. They allocate on the
original heaps. One can read the decision in d and the retry result
in q. Resetting d to unit afterwards recovers the original complete
outcome under the review contract, including for silent inputs.

Require both decision groups to occur, each with its own conditional
retry guarantee. Under the same private-root and port conditions as the
size test, [this is equivalent](CSL/CommandDecisionTest.lean) to
requiring both well-formed decisions from the standalone reviewer.
[Reflection of both contributions](CSL/CommandBefore.lean) accounts
for every actual output in both directions. The [claim example](CSL/CommandDecisionCases.lean)
distinguishes matching from blanket rejection. The waiting example
checks both a direct reviewer and one that allocates a temporary.
Neither has to answer the pending ticket. Presence of both decisions
does not specify which ticket should be approved.

### Can a correct decision be attributed to the right input?

Take exactly two requests. In both, q points to r. The consent bit
stored in r is true for one request and false for the other. A
reviewer checks that bit. Its faulty replacement flips it first.
The flip happens **after** the client allocates its working cell.

For this one pooled precondition the clients satisfy the same triples
for [every public postcondition](CSL/CommandConsent.lean). Each returns
both decisions. Separating the two input classes distinguishes them.
The proof moves the [opening allocation](CSL/CommandOpening.lean)
to a supplied workspace for this [particular suffix](CSL/CommandAuditOpening.lean),
then uses the fact that flipping twice restores the original cell.
It does not equate the two implementations on a particular request.

The same precondition and postcondition suffice if the test can
read consent before invoking the client. Use just the existing root.

```text
if *r then
    client
    if *d == true then skip else *d := unit
else
    client
    if *d == false then skip else *d := unit
```

An incorrect answer leaves a forbidden marker. A missing class
cannot borrow progress from the other class. The [general theorem](CSL/CommandInputTest.lean)
allows arbitrary inhabited input classes recognized by a read-only
Boolean expression. The full postcondition for each class must imply
the corresponding Boolean in d. One pooled test is equivalent to
both class contracts. On accepted inputs, the test preserves even
the original outcomes at each fixed policy. The proof also gives
a converse to Input Sum when no normal exit from one class can
belong to a different promised output class.

The [installed client test](CSL/CommandConsentTest.lean) accepts the
honest reviewer and rejects its replacement. With a private root,
it characterizes the standalone class contracts including the
resource shape and the expected decision. No new syntax, extra
allocation, or runtime binding is used.

### Does each provider handle both decisions?

A single root cell starts as a route bit. The client picks a linked
provider and reuses that same cell as a descriptor, so the bit is gone
by the time the decision is written. An [acceptance test](CSL/CommandRouting.lean)
can retain the origin in the final value of the same cell.

```text
if *d then
    run first client
    if *d then *d := (true,true) else *d := (true,false)
else
    run second client
    if *d then *d := (false,true) else *d := (false,false)
```

All four pairs are literal constants. The two clients are fixed at
link time. Whole-value equality suffices to decode the Boolean, with
no dynamic pair constructor or projection. When the test passes,
decoding the report restores the exact uninstrumented outcome for
each input and allocator, even before a further allocation.

At entry take the [product](CSL/CommandSelector.lean) of a request
group with the two routing cells. Each provider faces exactly the
same requests. To recover a provider's contract from the test, keep
its actual policy assignments and add the other route using the same
underlying requests. Only outputs of the tested provider can bear
its mark. This argument permits different request groups on different
tests and does not require a product at return.

For the [installed audits](CSL/CommandAuditRouter.lean), both providers
must produce both decisions, with a conditional retry guarantee in
each of the four classes. Under the private-root assumptions, passing
this one test is equivalent to both standalone reviewer contracts.
Direct and staged reviewers pass, even with a pending request.
[Two selective providers](CSL/CommandProviderGap.lean) fail. One
waits forever on refusals, the other on approvals. Their ordinary
pooled log still exhibits both decisions and passes the pooled retry
test. This example distinguishes two acceptance criteria.

### Which retry logs can actually occur?

The earlier retry contract requires a success whenever a retry occurs.
It allows the group consisting of success and failure alone. The
[three-state logger](CSL/CommandLogAlternatives.lean) rules this out.
Failure requires an offer of the ledger address and an offer of another
address on the **same** heap. Repeating the first choice gives success.
Choosing the other address first avoids the retry. These witnesses use
the same original input and policy.

For any one well-formed decision with an initialized workspace, let the
header, ledger address and workspace address be distinct. The following
are exactly the [possible groups](CSL/CommandLogRange.lean).

| No attempt | Success | Failure | Realization |
| --- | --- | --- | --- |
| yes | | | Prefer a different free address |
| | yes | | Prefer the ledger address |
| yes | yes | | Use the two preceding policies on the same input |
| yes | yes | yes | Offer all free addresses |

The third row is impossible with just one policy on that input.
Every public postcondition for the fixed input follows from the
four possibilities, with the workspace returned clean. Removing
[one write](CSL/CommandMissingWrite.lean) counts non-attempts as
successes and passes the earlier contract. It fails this sharper one.

The [installed clients](CSL/CommandLogDelivery.lean) preserve the sharper
bound in each provider and decision class with no change to the required
reviewer contracts. Attainability of the four individual groups does
not imply that arbitrary combinations of groups are possible across
classes.

### Can approvals and denials share the same retry states?

Take the three requests above (pending, positive, zero), distinct
header, ledger and root addresses, and an arbitrary old root value.
The following services all satisfy the **same exact review contract**.
They give different public postconditions after the client allocates a
workspace, logs each decision and returns the workspace.

| Service | Allowed retry groups for approvals and denials | Pairs |
| --- | --- | --- |
| [Direct review](CSL/CommandAuditRange.lean) | Any two of the four groups above, possibly equal | 16 |
| [Review with a possible veto](CSL/CommandVetoRange.lean) | Approval group included in denial group | 9 |
| [Wait on zero too, then allow a veto](CSL/CommandAuditWait.lean) | Equal groups | 4 |

Each linked theorem characterizes **all** public postconditions. The
counts follow by listing the allowed pairs. Waiting on zero sacrifices
an answer for that input. The last service is unsuitable if the caller
also tests zero in isolation.

[Move the veto](CSL/CommandVetoMove.lean) to a choice between keeping
the final decision and setting it to false. Before issuing a receipt,
the logger normalizes both decisions to the same heap. This makes the
rewrite valid at the same policy on each admitted input, even for a
replacement veto library using temporary allocations. The library must
deliver both the original decision and denial on each decision class
under the upper-bound contracts, with a disposable ledger on approval
and only the header on denial. The proof then uses independent framing
on the [last choice](CSL/CommandVetoProduct.lean) with the complete
retry group as background.

The [tests and strict counterexamples](CSL/CommandLogInclusion.lean)
use only the two final cells. Direct review need not share even one
state. A veto can leave additional states on denials. The decision
cell is modified, so the product is a property of the result.

### Can two installed tests certify a veto library?

Reserve one root outside the library ports and distinct from the header
and ledger. Run the logger with the candidate as its reviewer.

| Upper input alongside the root | Required marks in the result |
| --- | --- |
| Approval with a ledger of any content | Both approval and denial |
| Denial with just the header | Denial only |

Check safety and progress, and require exactly one other cell at each
exit. Its address and value need no inspection. These are [two
contracts](CSL/CommandVetoTest.lean) over all allowed groups and
policies. The same root works even when its address occurs in the
ledger. [Rename the entire group](CSL/CommandPrivateInput.lean) by
an injection fixing the ports to reserve the root. The input allows
the moved ledgers and the local result reflects back.

Passing is [equivalent to substitution](CSL/CommandVetoLink.lean) for
the reference veto after any reviewer satisfying the decision layout,
inside this audit, before any suffix. The deployment can use another
root. A provider may erase the ledger value, which a different caller
could see. [Accessing the test root](CSL/CommandVetoBoundary.lean)
can mask a fault if the root is a library port or a test insists the
ledger hold that pointer. Even a [single exact batch of all
ledgers](CSL/CommandVetoBatch.lean) can miss a deterministic split
that never offers both decisions to an individual approval.

## Historical model and supporting proofs

The sections below describe the earlier value-returning interface.
Some proofs are generic in the state or are transported through the
unit embedding. Results about binders, expression effects and older
clients require a separate command proof before use in `CSL.Cmd`.

<details>
<summary>Value-returning expressions, client studies and limits</summary>

## Value-returning expressions

Import `CSL.HeapSyntax` and open `CSL.HeapLang`. The following example is
the source of the [batch counter](CSL/Drain.lean). The input is the caller's
pointer. Every guard, including the final false test, updates that cell.

```lean
import CSL.HeapSyntax
open CSL CSL.HeapLang

noncomputable def drain {Loc : Type} [InfiniteLoc Loc] : Comp Loc :=
  fromInput fun p =>
    [heap| let: q := ref #0 in
      (while: (let: n := !p in p <- (n - #1) ;; (#0 < n)) do q <- (!q + #1)) ;;
      let: total := !q in Free q ;; total]
```

Starting with a single cell containing a natural number `n`, the program
returns `n`, leaves the cell at `-1`, and releases the private counter.
The proof covers all allocator choices. It also proves a full product
frame for this contract.

* A [value](CSL/Heap.lean) is unit, an integer, a Boolean, a location, or a
  pair of values. A heap maps abstract locations to values. A location type
  only needs a fresh identity outside any finite list. Locations can be
  compared, stored, passed, returned and reused after release.
* [Source expressions](CSL/HeapLang.lean) are shallow. A binder supplies a
  symbolic variable. `let:` preserves lexical capture and `;;` discards the
  first result. Use `fromInput` for the input, `withParam` for an extra
  explicit argument, and `invoke` to call a separately defined unary library
  in its own scope. Use `choose` or `choices` for nondeterminism.
* [Notation](CSL/HeapSyntax.lean) includes integer literals and parameters,
  `#true`, `#false`, `#()`, pairs, `Fst`, `Snd`, `ref`, `!`, `<-`, `Free`,
  equality, arithmetic, comparisons, conditionals and loops. Braces splice
  expressions. Binary operands, including pairs and stores, evaluate right
  to left. A non-Boolean condition faults. A false loop test returns unit.
  [Tests](CSL/SurfaceTests.lean) distinguish these choices by their effects.
* This first-order sequential notation is inspired by HeapLang. It retains
  CSL-OSL allocation and reuse. There is no concurrency, probabilistic
  interpretation, object-level function space or general recursion interface.

## Writing a contract

An input name in `[csl| ...]` belongs to the program. An atom binds its own
value. The input and output types can be arbitrary context assertions. For
example, the exchange below reads a cell, replaces its contents, and returns
the old value.

```lean
import CSL.JudgmentCases
open CSL CSL.HeapLang

example {Loc : Type} [InfiniteLoc Loc] (p w : Value Loc) (n : Int) :
    [csl| q : (v. v = p ∧ p ↦ w) ⊢ let: y := !q in q <- #n ;; y :
      (v. v = w ∧ p ↦ .int n)] :=
  (read_at p w).bindPair (replace_at p w n)
```

* [Judgment notation](CSL/Judgment.lean) expands to `Triple` with `fromInput`,
  or to `Triple` with a closed expression's `run` when there is no input name.
  An atom such as `(p. p ↦ w)` specifies the full set of matching rows.
  `Upper (p. p ↦ w)` bounds the actual rows. In an atom, an equality can
  stand alone, a pure condition can precede a heap predicate with `∧`, and
  `∃ p,` ranges within the current row. General heap predicates remain available.
* An ordinary `bind` passes one entire intermediate assertion. A separately
  scoped call uses `invoke`. When a lexical body needs both values, the
  proof can pass `(q,!q)` and use a pair pattern `(q,y)` at that cut.
  `bindPair` checks a program equality for the concrete change of scope.
  An arbitrary host callback may require a separate proof. A pair pattern
  on a non-pair faults. No input is implicitly retained in the postcondition.
* [Worked examples](CSL/JudgmentCases.lean) include choice, nested allocation
  and release, and a branch that clears a flag. [Control](CSL/Control.lean)
  gives sufficient rules for effectful guards and bounded countdowns.
  The [scheduler](CSL/Schedule.lean) calls a replaceable job at each remaining
  index below the batch size. Each job must finish on the group, avoid faults
  and return only empty heaps when called on an empty heap. The caller discards
  the receipt and frames its counter. The last test decrements zero to −1.

## What the proofs cover

[Computation](CSL/Computation.lean) uses a read-only allocator over a set
of normal outcomes and possible fault. The empty outcome represents
absence of both. An invalid pointer or missing cell gives exactly the
singleton fault. The allocator returns only fresh locations.

There are two distinct construction proofs.

1. `Prog` is the internal closure used by [local simulation](CSL/Simulation.lean).
   Semantic helpers such as arbitrary `ret`, `input`, value guards and
   `HeapLang.Raw` support reasoning about denotations. A proof of `Prog`
   alone does not establish source expressibility.
2. The public [expression constructors](CSL/HeapLang.lean) generate families
   of denotations over lexical environments. They never pass a runtime
   value to a host continuation. [Renaming](CSL/Renaming.lean) proves that
   swapping locations consistently in parameters, nested pairs, heaps and
   the policy transports the entire outcome, including faults.
   [Opacity](CSL/Opacity.lean) rules out extracting a nonconstant integer,
   bit or receipt number from a singleton first allocation offer.
   This property is proved by construction. It is not an admission test.

[Capability](CSL/Capability.lean) and [Triple](CSL/Triple.lean) interpret
assertions on nonempty visible groups. Each run keeps the same allocator
across calls. A triple requires safety and at least one normal result
across the group. Individual inputs may diverge. See [primitives](CSL/Primitives.lean),
[group rules](CSL/Rules.lean), [branches](CSL/Branch.lean), the
[value iterator](CSL/Loop.lean) and the [effectful loop](CSL/HeapWhile.lean)
with its least fixed point proof.

[Ordinary frame](CSL/Frame.lean) follows from local simulation.
[Columns](CSL/Fiber.lean), [auxiliary contracts](CSL/Contracts.lean) and
[allocator independence](CSL/Blind.lean) support stronger conclusions.

## When is product framing possible?

[Two rules](CSL/FrameRules.lean) use ordinary triples. To guarantee
the same specified rows across all backgrounds, prove a lower bound
on the atom describing those rows. For a full product at an upper
input, if fixing the argument and parameters fixes the local heap,
give a tight auxiliary postcondition for each such case. The public
postcondition can stay loose. Both criteria are equivalences for
their stated classes.

[A job](CSL/ScheduleFrames.lean) can return its request number or the
identity of a released cell. The number is available in every
background, while the complete receipt set can vary. The scheduler
discards each receipt. Its complete outputs form a product with any
background, even for batches with different pointers and sizes.

[Private framing](CSL/PrivateFrame.lean) also rules out a private
address inside a result or a local heap value if no input data contain
it. The restriction to public unary programs matters. The
[checked scheduler](CSL/CheckedSchedule.lean) tests each receipt against
the live counter pointer and faults on equality. Its proof uses the
same integer job contract, with no private pointer in that contract.

Fix a generated program and a valid triple. [Full product framing for
every background](CSL/FrameTests.lean) holds exactly when each admitted
input group with a shared free location determines a single complete
visible output group across all allocator indexings. With no shared
vacancy, only the empty heap can be framed. Equivalently, test just two
background groups at each location: the empty heap together with a
cell containing true, and the empty heap together with a cell containing
false. These tests require a product, with no prescribed local result.

[Ordinary contracts](CSL/FrameSources.lean) can exclude each candidate
exit or guarantee it from one input, which may differ between exits.
For an upper bound on an Atom this reduces to equality of the complete
outcome under all policies at each admitted row. [Examples](CSL/MarkerCases.lean)
show why one marker content can miss a failure and why groups with no
shared vacancy have to be treated separately. The characterizations
quantify over groups and contracts, with no decision procedure assumed.

[The cache example](CSL/RefreshCases.lean) separates the two levels.
The client either reads its old Boolean or attempts a refresh, stores
the result and reads it back. A reuse test as supplier can change the
complete outcome for **each** old bit. Taken together the two cache
hits already guarantee both possible consistent exits. The exact group
frames independently, while its upper closure does not.

## Inferring a contract for optional work

[Bounds](CSL/Rules.lean) allows implementations ordered by inclusion of
complete outcomes as well as larger and smaller input groups. A smaller
implementation can supply progress. A larger one must account for all
faults. For [cache refresh](CSL/Refresh.lean) the library need only be
safe and return a Boolean with an empty heap whenever it returns. A
permanently blocked library qualifies. Adding a false reply to the
library **in the proof** expresses this as an ordinary triple.

[The converse](CSL/RefreshContract.lean) recovers the same library
contract from the client at one fixed cell and one old bit. Every
[particular outcome](CSL/Lift.lean), including a fault, can be repeated
away from finitely many locations. [Renaming](CSL/Reflection.lean)
then moves a spare cell to the chosen location. This uses the public
library interface and a data-only input. [Boundary cases](CSL/ReflectionCases.lean)
show the effect of supplying the cell's address or testing for that name,
and why checking the allocator offering all free locations alone cannot
establish progress.

## Uniform progress

For a **fixed input row**, if each policy has a finite successful run
of a public loop, one outer unfolding depth suffices to keep at least
one such run per policy. This follows from a more general finite-cover
theorem for arbitrary families of first-order programs. The proof uses
[finite tables of offers](CSL/PolicyLimit.lean) and [induction on program
construction](CSL/FiniteCover.lean). It needs neither countable locations
nor deterministic allocation.

[The group result](CSL/Uniform.lean) allows an infinite exact input
group. For increasing approximations it preserves safety, collective
progress and the upper closure of any postcondition. Finitely many
required hits with finitely supported tests can be retained as well.
In particular a finite exact output can be kept in full. [Counterexamples](CSL/Counter.lean) separate this from a bound across all input
groups or preservation of every member of an infinite output. The proofs
establish existence. Computing a bound remains a separate question.

## Reasoning about let

Consider `let x = choose(0,1) in x`. The result must contain both numbers.
[Each fixed call](CSL/BindCases.lean) can establish its own contribution,
but neither one can establish both witnesses. A common postcondition
also needs to survive the union of the actual contributions.

[Total nondeterminism](CSL/Total.lean) isolates this issue from faults,
divergence and allocation. Exact singleton tests already determine the
whole computation. For a fixed support, allow each label its own input
and output predicates. Combining these independent contracts by union
and consequence works exactly when the suffix accepts every table made
by taking each column from any reachable table. Shared parameters allow
a cover by cases, each subject to the same test.

* [Equality test](CSL/Matching.lean). Choose any label, then compare it
  with an unchanged input. Reaching true requires one effective case
  per possible input. Returning just the label instead needs one case
  for the entire problem.
* [Identity](CSL/Coin.lean). Choosing 0 or 1 gives each label the same
  group of heaps without touching memory. To keep this equality through
  an independent cut requires one case per allowed heap group, even if
  the continuation can use arbitrary group assertions. The ordinary
  group cut and the matching fixed-call proof both work. The bound is
  on parameter values at this cut, not on formula length or proofs that
  frame the whole expression.

For [several required hits](CSL/Targets.lean), each case must assign
each target a label that works for every table in the case. Two
separate proofs can choose cases independently before conjoining the
postconditions. [At the public tail](CSL/UniformLabel.lean), the upper
bound and the fixed-label calls can be checked with ordinary triples.
This test assumes fixed support and leaves unrelated labels free to
be silent.

[The fixed-argument rules](CSL/Bind.lean) first select a whole intermediate
group and then its nonempty heap fibers. Fixed calls have heap-only
preconditions. Combining their ordinary triples costs exactly one extra
obligation beyond a public intermediate contract. Each active fiber must
make progress on its own. This can fail even for code without allocation.

[An alternative proof](CSL/BindRecovery.lean) gives every call a fallback
unit answer and wraps every genuine result in a pair. After merging, a
final call drops the fallback and unwraps the pairs. The composite equals
the original computation at each policy, including faults and empty
outcomes. With arbitrary semantic assertions this recovers exactly the
cuts available to group contracts. It still has the [public cut
limitation](CSL/Cut.lean) when a client relies on hidden policy information.

[Dependent postconditions](CSL/Hiding.lean) give a short derived rule
when the intermediate atom fixes the possible arguments and their heap
groups. Hide only *active* arguments inside the result atom. An outer
logical witness can correlate the different calls. Independent predicates
on heap groups are lossless exactly when whole fibers can be recombined
at fixed support. Covering a diagonal of distinct heap groups requires
at least as many distinct witness values, even with just two labels.
[A cache client](CSL/HidingCases.lean) needs one shared bit to guarantee
both readbacks. These results leave the core group bind unchanged.

[Scope tests](CSL/Scope.lean) distinguish a lexical variable from the
value crossing a contract boundary. The source can still say
`let: y := !p in Free p ;; y`. At the cut the proof uses `(p,!p)` and
then `Free (Fst z) ;; Snd z`. The two programs agree on all outcomes at
each policy. A Boolean example explains why two exact endpoint types
alone need not determine which input produced which output. A separate
allocation example shows why a contract must be able to relate each
returned pointer to its own heap.

[General lexical bindings](CSL/Lexical.lean) have the same factorization.
For each body there exists one public unary continuation on a pair that
works with every producer. This is an existence proof using the existing
construction witnesses. It does not implement an automatic compiler.
When a sequence drops its first result, only the input needs to be passed
on. [Two linked cells](CSL/Peers.lean) show the smallest contract needed
by a caller that frees its own handle. Two implementations meet it. A
third has exactly the same ordinary output contracts as the first at
the specified input but makes this caller free the same cell twice.

### What has to cross a cut?

[Closed let](CSL/Result.lean) factors through a single public unary
body for every producer. An explicit pair can keep the argument through
one call. Dropping it with `Snd` preserves exactly the available public
cuts. [Projection](CSL/Projection.lean) explains when an extra result
coordinate can be eliminated and how to recover the contributors of a
visible sum inside the actual indexed output. An old key survives in the
graph of normal exits precisely when some source with that key returns.

The answer depends on what the next client can do.

* For [ordinary cuts](CSL/PublicCut.lean), two commands can always
  replace each other on either side precisely when they have the same
  weakest public preconditions. These quantify over every policy
  placement of a visible group. Composing them can lose information.
* For [continued execution](CSL/Future.lean), test the actual collection
  with each allowed suffix. Keep its visible normal results, including
  the empty set, and collapse all faulty outcomes. With identity and
  composition this is the coarsest equivalence supporting the tests,
  execution and unions. [Examples](CSL/FutureCases.lean) place public
  unary programs strictly between observing a group and retaining
  every policy assignment on legal intermediate states.
* For [exact indexed execution](CSL/Extension.lean), component dependence,
  preservation of arbitrary unions and propagation of an isolated fault
  characterize the Kleisli extensions of semantic arrows. Program
  construction remains a separate requirement.

### Which allocation offers matter at a cut?

A single reply or fault of a generated computation needs only a
[finite list of offers](CSL/Offers.lean). At a cut we can ask whether
one source of a given row supplies all the offers on such a list.
[Composition](CSL/OfferView.lean) combines the list requested by the
suffix with the evidence for the preceding reply. The empty list
recovers ordinary row membership. A separate bit tracks failure.

For **all semantic arrows with finite positive evidence**, these
questions are exact. The [least testing family](CSL/PolicyTests.lean)
for all ordinary contracts consists of policies with one default at
each heap and finitely many additional offers in total. Tests can mix
policies arbitrarily. This family suffices for every public program.
[Unvisited heaps](CSL/Unvisited.lean) explain why both lower bounds
are strict overestimates for generated programs. In particular one
fixed single-valued policy can be dropped from that family while
preserving all ordinary contracts.

For the [public unary language](CSL/PublicPolicies.lean) a family of
test policies suffices exactly when each source can be replaced by a
nonempty set of test policies at its row. A single replacement must
give the same union of replies simultaneously for every body safe on
the tested policies at that row. Individual bodies may be silent.

[Borrowing and releasing a cell n times](CSL/Borrow.lean) returns a
list of dangling identities alongside the input. This public test
defines a precise information bound. A computation factors through it
and a policy-blind semantic suffix exactly when each reply or fault
has evidence from at most n offers at the initial heap. The bounds
are [strict](CSL/BorrowTests.lean). For n positive the test policies
must realize every nonempty fresh set of size at most n exactly at each
heap. Two disjoint families can do this, so even a coarsest observation
need not select a least family of testing policies.

### Can one observation explain another?

For [complete outcomes](CSL/Factor.lean), suppose two arbitrary inputs
giving the same visible result after `f` always give the same visible
result after `c`. This is equivalent to an indexed equation
`c = f ;; g` with a policy-independent semantic suffix `g`. For a
specific precondition and a valid first stage, compare observations
on its Fusion to obtain equality of visible results on the original
entrances.

For [ordinary assertion satisfaction](CSL/FactorTests.lean) on a domain
closed under nonempty unions, it suffices to translate each single-row
membership test separately, pointwise on actual inputs. One common
blind suffix then translates every postcondition. On arbitrary domains
the [exact criterion](CSL/FactorBounds.lean) uses a shared safety bound
and one hit per requested row. It also gives a canonical construction.
The suffix need not be expressible as a program.

[Two clients](CSL/FactorCases.lean) distinguish interpreting a joint
reply from running a suffix, and finding an alternative factorization
from establishing a cut for the original library.

### How expressive must the intermediate assertion be?

Fix the suffix and desired postcondition. Permit arbitrary entrances
and an identity prefix. A proposed class of assertions preserves every
existing public cut exactly when it contains the weakest precondition.
[The necessity proof](CSL/Intervals.lean) takes the weakest precondition
itself as the entrance. For a fixed entrance the requirement can be weaker.

An assertion is order convex if every nonempty group between two of
its models is also a model. These assertions are precisely the
conjunctions of a shared upper bound chosen from a family and a family
of required hits. [Taking weakest preconditions](CSL/BoundsCut.lean)
preserves this form, with the same index types. There is an exact rule
using only separate contracts for producer and client. The general
representation may require very large index sets.

For a [downward closed postcondition](CSL/UpperCut.lean), any valid
composite of generated programs admits a public cut if the cut can
preserve collective progress. Each required hit additionally needs
one guaranteed contributor in each intermediate group. Distinct hits
can rely on different contributors. [An implication between two
hits](CSL/TestLimits.lean) can require a nonconvex cut.

[Ledger finalization](CSL/Finalization.lean) infers the precise producer
contract needed to record two decisions under one request number.
A pending path may give up the ledger and wait forever. Only the
answered paths need a cell. The producer may use any implementation
of the submission service. The grouped client preserves both decisions
per number and admits an independent background.

### How many witnesses have to be checked together?

Say that hitting every target in a family forces a hit on another
target. For nonempty index type `I`, conjunctions of these implications
have an [exact description](CSL/JointCoverage.lean). If every tuple
of rows indexed by `I` in a group fits in a subgroup satisfying the
assertion, the group must satisfy it too. Tuples may repeat rows.
Weakest public preconditions preserve this property. One position
gives closure under nonempty unions. In the [ledger](CSL/JointLedger.lean),
two suffice to compare request numbers. Using just one would require
a single number for every possible call.

At a fixed visible input, one premise can be chosen to imply the
conclusion on every indexing. Otherwise, merging executions witnessing
the failures would refute the original contract. [This exchange](CSL/JointCut.lean)
holds for all union-closed entrances exactly when failures of the
conclusion are closed under nonempty unions. The choice of premise
can depend on the whole input. [Tests on a single row](CSL/Reachability.lean)
can recover the relevant predicates even for calls that may be silent.

An implication with n premises has a [sharp bound](CSL/Alternatives.lean).
Whenever a public cut exists, a disjunction of at most n + 1 contracts
suffices. Each requires a row bound and one hit. One case ensures the
conclusion directly, while each other case checks a single implication.
Even identity on empty heaps can require all n + 1 if each alternative
must be order convex and closed under binary unions. The bound applies
only to this disjunctive form of the intermediate contract.

### Does the client own this handle?

Consider `if: x = #() then ref #() else x`. The caller can request a
fresh cell or forward an address on the empty heap. An address alone
does not tell the client which of the two calls took place.

[Universal contracts](CSL/Saturation.lean) can require less information
than replaying each actual execution. For every client that is safe and
collectively live on every allowed input, an extra intermediate state
must give a visible outcome already attained by some actual input. The
input can depend on the client. This gives the largest enlargement that
preserves all such contracts. It supports sequential calls and unions of
sets of possible executions. [An upper atom](CSL/Admission.lean) can be
tested one row and policy at a time for a fusion-closed entrance, even
if the target postcondition relates different outputs.

[Handle issuance](CSL/Handle.lean) admits an exact public boundary.
Allow any nonempty group of legal requests, including the possibility of
requesting a fresh cell alone. For a client to be able to use an ordinary
cut for every valid postcondition, the following bounds apply to the
**whole client class**.

* For all public unary bodies, it is necessary and sufficient to allow
  at least one forwarded address.
* For all bodies with an extra fixed value, allow each address occurring
  inside that value and one other address.

[The proof](CSL/HandleScope.lean) uses renaming and ordinary local
simulation. If a whole class of addresses is missing, a client can free
and test reuse just in that class. The same module gives a legal state
admitted by all the common contracts whose individual future observations
match no single execution of the library.

### Can one client check every replacement?

Fix a reference implementation and an entrance on which it is safe and
collectively live. [One ordinary client and postcondition](CSL/JointTests.lean)
characterize preservation of **all** valid postconditions after **any**
public unary client. The same client works for every proposed replacement,
even when changing the entrance. Checking that its reference contract
has a public cut is equivalent to availability of cuts for all these
contracts. A separate theorem covers lexical let bodies that use both
the original value and the reply. It does not assume a public cut.

* A [countable family](CSL/Experiments.lean) generates every public
  unary denotation by unions, including faults. Finite loop unfoldings
  and samples at integer argument pairs suffice. Locations are never
  enumerated.
* [Choose](CSL/Survey.lean) between returning unit and running a numbered
  experiment safe on every reference execution. Return its number paired
  with its result, retaining the final heap. The unit branch makes the
  test collectively live even when some experiments are silent.
* Require the whole visible result to be one that the reference can
  produce. One reference execution then agrees on **all** universally
  safe clients at once. The handle example above still separates this
  from agreement on clients that can fault on some reference input.

The selection of safe experiments and the postcondition are relative
to the reference. This uses the language's arbitrary choice and general
group predicates. It gives no finite or computable testing procedure.

### What if experiments must be fixed in advance?

Count one unary program as a test and allow every ordinary postcondition
on it. To transfer common observations from any **finite** family of
legal indexed collections to a candidate, [countably many fixed tests
suffice](CSL/ProbeBasis.lean). One distinguishing coordinate per
reference can be combined in a single finite choice. For arbitrary
families, selections indexed by all subsets of the naturals suffice.

Both bounds are [sharp](CSL/ProbeTests.lean). On just [two fixed
visible rows](CSL/Replace.lean), no finite list works even for one
reference. A countable sequence of references can already force a
sufficient test family to realize every subset of the naturals as a
failure pattern. The proof uses the frame simulation and pointer
equality. These bounds concern fixed tests on collections. A countable
basis still suffices to represent the behavior of **one** collection,
provided its joint information is retained.

### Can the first call guide a second experiment?

[One test per ordinary interface](CSL/Adaptive.lean) suffices for
every supplier of that interface and every public unary client safe
on it. A client may be silent on some inputs. The test program depends
only on the interface. Its required postcondition can depend on the
supplier and the entrance.

For a generated reference with a valid contract, ask a fixed countable
list of upper-atom questions on the reference **alone**. The conjunction
of the accepted bounds is the largest interface on which all public
clients with a valid composite contract are safe. Select one joint
test using just these answers. Transferring every ordinary postcondition
of the tested composition is then equivalent to transferring the
contracts of all public unary clients. Each round allows a whole theory
of postconditions. The theorem gives no finite decision procedure.

[Two reservation services](CSL/Reservation.lean) have identical
single-call theories at the same three-row entrance. A client frees
a live handle, allocates again, and checks for reuse. Both compositions
are safe and collectively live, but only the first guarantees a true
reply. Any [fixed family of tests](CSL/ReservationTests.lean) that
can detect every such discrepancy must realize all subsets of the
naturals as failure patterns, even given the complete theory for
each test. This uses arbitrary integer routing functions and countable
choices, with pointer identity accessed only by equality. The size
bound concerns the semantic language.

### Substitution inside a choice

When an alternative branch can use the same indexed input, matching
some other reference execution need not preserve the contract. At a
fixed entrance, compare complete visible results on **the same input**
after each suffix safe on the reference throughout that entrance.
[This is exact](CSL/SameInput.lean), including when the reference arm
alone is silent. [A swap of two flags](CSL/BranchClients.lean) separates
this requirement from preservation of every sequential contract.

For replacement across **all** entrances, a finite wrapper suffices.
Choose between unit, the candidate reply paired with false,
and the reference reply paired with true. On the maximal safe domain
of the reference, require the two families of value and heap results
to agree after dropping the bit. The unit alternative makes silence
observable. The postcondition compares ordinary lower-of-upper tests.

[The resulting preorder](CSL/Refinement.lean) requires exact equality
at every policy on each row safe for the reference at every policy.
There is no obligation on any other row. This is the largest relation
on public unary programs preserving all triples and compatible with
postcomposition and choice. It also supports preceding calls, lexical
let and effectful loops. Any reached row and any fault from that row
can be combined at the policy offering all fresh addresses. This uses
program construction. Comparing normal results at this policy alone
would be unsound.

### What if the client only needs safety and a bound?

[Safe domains](CSL/SafeDomain.lean) give two distinct guarantees when
the behavior on unsafe rows is unspecified. Suppose the first call
is safe. Every completion of the second is safe after that call iff
the second is safe on every possible intermediate row. Some completion
is safe iff the second is safe on each intermediate row reached at
every policy. For a common completion on several entrances, the source
of that row can vary with the policy. These statements allow arbitrary
semantic completions. The [pointer example](CSL/DomainCases.lean)
separates them from generated replacements.

A [safety bound](CSL/BoundsBind.lean) describes possible normal exits
and rules out faults, permitting silence. An ordinary triple with a
distinct fallback can observe it. On generated programs these bounds
compose exactly, respect framing, and require only the policy offering
all free locations. On general computations the exact criterion is
that, wherever the original composition is safe, every final outcome
possible with separate policies is possible with a shared policy.
This includes faults. A different intermediate witness is allowed.
The full triple judgement also checks progress and group properties.

### Which heaps does the comparison need?

Keep the input value fixed. Every safe finite heap contains a
[minimal safe heap](CSL/Footprints.lean). Agreement there extends to
every safe heap because both programs see the same transformed policy.
These heaps form the least safe family generating the domain by
disjoint extension. Additional reasoning such as symmetry could
reduce tests further.

For [read, write and free](CSL/AccessClients.lean), exactly the ordinary
one-cell specifications characterize replacement. A buffered read can
use a private allocation, return its content and release it. A caller
can still free the original mailbox. A product frame transfers from
the direct read even for a functional postcondition chosen by the caller.

A [notification](CSL/Notification.lean) compares a fresh address with a
saved pointer. On a match it sets a flag. The original releases the
temporary cell first. Owning either the saved address or the flag is
enough. For distinct addresses each single cell is minimal. With only
an initially false flag, the [strongest public postcondition](CSL/Admission.lean)
allows every nonempty subset of the two flag states. The local comparison
still works. Delaying release preserves all contracts and additionally
avoids a fault if the two addresses coincide on an empty heap.

## How much does the input type matter?

Changing the input type makes a difference. For the two linked
cells, give the caller an extra cell that records which end it chose.
An ordinary postcondition can now check that this end survived.
[The examples](CSL/SnapshotCases.lean) test this distinction and show
why saving the input still cannot recover a hidden allocation policy.

[For public unary expressions](CSL/Snapshot.lean), inclusion of **all**
ordinary contracts is equivalent to inclusion of all contracts that
return the argument alongside the result. This characterizes replacement
for lexical clients justified by a public cut on that pair. The proof
[reserves one location](CSL/Reserve.lean) by consistently moving all
locations, including dangling pointers in nested values. It transports
policies in both directions and reflects faults separately. The test
may change the input assertion even when no address was initially free
across the group. It uses arbitrary semantic context assertions. No new
program construct, persistent environment or computable assertion
translation is assumed.

### Two inputs suffice to compare libraries

[The test theorem](CSL/ContractTests.lean) reduces inclusion of all
one-call contracts to two-row input groups. One row can be fixed for
the original library. Only the other varies. The tests ask whether
seeing some output satisfying one predicate implies seeing an output
satisfying another. The predicates are unrestricted, so this is not a
finite decision procedure.

Provided the original library has some safe input with progress under
every policy, an equivalent condition applies at every universally safe
row. Each replacement outcome must be the union of original outcomes
under a **nonempty family** of policies for the same row. Silent
outcomes require actual silent witnesses. [Sharpness examples](CSL/TestLimits.lean)
use a silent branch and two samples of address reuse. They show why
singleton inputs, separate upper and lower bounds, or insisting on a
single matching policy give different answers.

## What must a forwarding client know about a wait?

The [lexical relay](CSL/Forward.lean) calls a filter, releases the
signal, waits, and logs a decision against the saved request. Its wait
gets only unit. The caller discards the reply. In this semantics a
[discarded call](CSL/Quota.lean) can be erased exactly when the call on
the empty heap is safe, makes collective progress and restores that heap
on every return. A single enabled request with one ledger suffices to
recover this contract from the complete client. This converse uses a
public library, a data-only argument, and an exact contract for the
ledger continuation. The test itself only needs the upper bound on its
results, together with the safety and progress of a triple.

The [ticket check](CSL/Tickets.lean) rejects malformed delays, parks on
false, or counts down in a temporary cell and returns the original
natural number. Its exact precondition uses the existing conditional
slice. Reclaiming the private heap is required on every scheduled
ticket. Requiring reclamation on a permanently parked path would be
strictly stronger. [Two complete implementations and counterexamples](CSL/ForwardCases.lean)
also show how a real leak at every return can pass a test that inspects
both decisions and the ledger but allows extra cells.

There is also a [batch test](CSL/Signal.lean). Use **any satisfiable
refinement** of the declared input family. In addition to safety and
progress, it suffices to check that every final heap leaves the released
signal address vacant. If a unit-input wait leaks, renaming can move a
leaked cell to this address. The [proof](CSL/Vacancy.lean) handles
arbitrary finite payloads, including stored pointers. Giving the library
the signal address invalidates the test.

More generally, [split the client contract](CSL/Discard.lean) into the
empty-heap wait contract and the original client with the wait removed.
The continuation needs only a construction proof. Take one admissible
input group. For each allowed result group and each row of the selected
input, some location must be vacant in that row and throughout the
result group. The location can depend on both. This gives an equivalence
even for a [batch releasing every singleton](CSL/DiscardCases.lean)
where no single location is free across the inputs. Moving the
existential inside the output atom would let a leaking allocation pass.

For the [filter contract](CSL/FilterTests.lean), test each passing row
alone and paired with each rejected row. These ordinary triples suffice
for arbitrary whole-slice postconditions. Two distinct possible passing
rows force silence on rejection. With just one, a store can turn a
rejected row into a duplicate of the unique success.

## How much of the ledger must a test inspect?

A [batch test](CSL/Batch.lean) pairs each request with its reply.
For data without locations, checking exactly these pairs and a heap
assertion with a common vacancy recovers every individual answer set,
including empty sets. One [strategy](CSL/Vacancy.lean) preserves all
renaming-invariant tests on replies beside any prescribed finite heap.
A [partial deterministic prefix](CSL/Deterministic.lean) permits an
unrestricted public cut. [Boolean choice](CSL/BatchCases.lean) shows
why policy independence of a prefix alone is insufficient.

For the fixed [forwarder](CSL/Acceptance.lean), checking exactly the
returned entries and vacancy of the released signal already recovers
the ledger and payload guarantees. The two necessary and sufficient
library obligations are the discarded-call contract and both Boolean
[projected decisions](CSL/Decision.lean) with empty heap at each
enabled key. A [receipt with a released pointer](CSL/AcceptanceCases.lean)
in the ignored field meets these obligations. For arbitrary passing
libraries, the test guarantees a new deployment precisely when its
enabled destinations were covered. The two deployments can have
different ledgers, gates and payloads.

## Clients and limits

| Question | Proofs and counterexamples |
| --- | --- |
| Can a ledger use different receipt services? | [Lexical client and contract](CSL/Receipt.lean), [implementations](CSL/ReceiptCases.lean) |
| Can a bounded wait preserve both ledger decisions? | [Exact filtering](CSL/Gate.lean), [one bound before framing](CSL/Pacing.lean), [sharp cutoffs](CSL/PacingCases.lean) |
| Which decision sets survive numbering collisions? | [Numbering](CSL/Numbering.lean), [partial keys and copying](CSL/NumberingCases.lean) |
| How does unbounded external input differ from internal choice? | [Polling contracts](CSL/Queue.lean), [exact bounds](CSL/QueueCases.lean) |
| Can one-call contracts determine retry progress? | [Two attempts, a surface loop and the ledger](CSL/Retry.lean), [grouping iterations](CSL/Loop.lean) |
| When can a disabled lane lack a ledger? | [Filters](CSL/GateCases.lean), [relay](CSL/Relay.lean), [two stacks](CSL/RelayCases.lean) |
| What does a retained pointer reveal after release? | [Lifetime](CSL/Lifecycle.lean), [common and independent frames](CSL/FrameCases.lean) |
| Can identical one-call theories fail to support replacement? | [Intermediate assertions](CSL/Cut.lean), [reuse test](CSL/Requery.lean), [policy pairs](CSL/PolicyPairs.lean) |

In [the ledger with a delay](CSL/Pacing.lean), the client uses a receipt
number as a local countdown before recording the decision against the
original request. For each public implementation and fixed request,
one finite outer depth retains both decisions for all ledger addresses,
old contents and disjoint backgrounds. The depth need not be uniform
across implementations or requests. The [examples](CSL/PacingCases.lean)
include an unbounded number source where one test suffices, and a
service where a short wait preserves progress but loses every rejection.

In [the retry client](CSL/Retry.lean), the first call receives unit and
a retry receives false. Each normal answer is Boolean and restores the
empty heap. Under this safety condition, a positive answer reachable in
at most two calls is necessary and sufficient for the loop's progress.
One library reverses the question after a miss. Another repeats it.
Their complete one-call triple theories agree, although the latter can
stall. Neither a time bound on every run nor fairness is assumed.

The earlier model permitted numeric observations of locations.
Those implementations have been retired. Receipt numbers now come from
explicit data choices and waits can come from input. The current negative
examples use only pointer identity. The generic contracts, polling iterator
and relay composition also quantify over semantic arrows. Source-level
claims require a source expression or a proved correspondence.

[Boundaries](CSL/Boundaries.lean) and [Regression](CSL/Regression.lean)
include failed rule variants, invalid accesses and mixed outcomes.

</details>
