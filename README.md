# CSL-OSL in Lean

A Lean 4 formalization of program logic for **nonempty sets of value–heap results**.
A contract can require every result to be safe, require particular results to occur,
and relate results from different executions.

## Reproduce the checks

Use Lean **4.35.0**, Lake and a POSIX shell. The toolchain is pinned in
[lean-toolchain](lean-toolchain). There are no external Lake dependencies.
With the pinned toolchain installed, run from the repository root:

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

## Reading the proofs

* [Heap](CSL/Heap.lean) and [Computation](CSL/Computation.lean) define finite heaps,
  a read-only allocator and outcomes that can contain both normal results and
  a fault. The empty outcome models absence of both. Addresses form an infinite
  subset of values. Reading, writing or freeing a non-address or an absent cell
  produces exactly the singleton fault outcome.
* [Simulation](CSL/Simulation.lean) proves locality by induction on the
  constructors of `Prog`. Programs are generated from primitives and composition.
  The allocator transformation is internal to the proof.
* [Capability](CSL/Capability.lean) and [Triple](CSL/Triple.lean) define assertions
  and validity. `Atom` takes a value-indexed heap predicate. A triple quantifies
  over allocator-indexed inputs. Each run keeps its allocator across calls.
  A valid output must be fault-free and have at least one normal result across
  the group. Individual inputs may diverge.
* [Primitives](CSL/Primitives.lean), [Rules](CSL/Rules.lean), [Branch](CSL/Branch.lean)
  and [Loop](CSL/Loop.lean) cover heap operations, group composition, conditional
  execution and the union of finite loop approximations.
* [Frame](CSL/Frame.lean) proves ordinary framing.
  [Fiber](CSL/Fiber.lean), [Contracts](CSL/Contracts.lean) and [Blind](CSL/Blind.lean)
  give conditions for stronger conclusions. Full independence of local results
  and background heaps can fail for generated programs.

## Clients and limits

| Question | Proofs and counterexamples |
| --- | --- |
| Can a ledger client replace a service that allocates a temporary buffer? | [Receipt](CSL/Receipt.lean), [ReceiptCases](CSL/ReceiptCases.lean), [Lifecycle](CSL/Lifecycle.lean) |
| Can a queue that blocks on some inputs still produce a complete receipt group? | [Loop](CSL/Loop.lean), [Queue](CSL/Queue.lean), [QueueCases](CSL/QueueCases.lean) |
| Which inputs to a filter, a wait loop and submission must have a ledger? | [Gate](CSL/Gate.lean), [Relay](CSL/Relay.lean), [RelayCases](CSL/RelayCases.lean) |
| Does each published number have both decisions, even when numbering policies collide? | [Numbering](CSL/Numbering.lean), [NumberingCases](CSL/NumberingCases.lean) |
| Can two services satisfy the same one-call triples and behave differently on repeated calls? | [Cut](CSL/Cut.lean), [Requery](CSL/Requery.lean), [PolicyPairs](CSL/PolicyPairs.lean) |

[Boundaries](CSL/Boundaries.lean) and [Regression](CSL/Regression.lean) check
unsound rule variants, assertion interfaces, dangling reads and mixed outcomes.
The development uses semantic predicates and denotational programs. It does not
assume that the assertions are decidable or that every semantic arrow is a program.
