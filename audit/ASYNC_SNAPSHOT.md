# One addressed cell, snapshot and online costs

[AsyncSnapshot](../advanced/AsyncSnapshot.lean) formalizes the comparison following Theorem 8 in namespace `SSM.Async.Cell`. It imports the stationary joint bound from `AsyncExact` and reuses the interval packing and bin lemmas of `PropTenSnapshot`.

Fix a cell with learning rate η in (0,1] and absolute tolerance ε in (0,1/2). Inputs range over the whole closed unit interval. State starts at zero. One step sends x to (1−η)x + ηv. The snapshot encoder receives the current exact real number alone. The stationary code starts at one label and computes its next label using the old label and the write. Both read at every legal finite history without a clock.

- `repeated` gives (1−(1−η)^n)v after n repeated writes. `reaches_below_one` realizes every x in [0,1) exactly with a suitable finite repetition and input. `dense` proves that the closure of the reachable set is [0,1].
- `snap_minimum` proves that the least snapshot alphabet size is ceil(1/(2ε)). The upper construction reads a bin midpoint. The lower construction picks a pitch strictly greater than 2ε with every packed point strictly below one. This avoids relying on attainability of the endpoint.
- `online_minimum` specializes the joint result to the one-element address type. It minimizes over all stationary codes with finitely many reachable labels, allowing infinite ambient label types.
- `one_address` evaluates both minima at the exact rationals η = 1/100 and ε = 1/1000. The online minimum is 49,901 reachable labels and the snapshot minimum is 500.

The snapshot count here assumes the full real input interval. The finite alphabet assertion of Theorem 8 applies to the online lower bound. No corresponding assertion is made for a snapshot on that restricted alphabet.
