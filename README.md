# Deciding stability in the plane

Lean 4 companion to Jun Liu’s manuscript. This is a partial formalization in progress.
The results proved so far include the compact tests for partial flows, the arithmetic
score, return-map criteria, and the Taylor-program local lower bounds. Some modules
are conditional on geometric or effective data. Their hypotheses are part of the
statements.

Run the following commands from a checkout with Git and Elan.

```sh
./fetch-proofs.sh
lake exe cache get
lake build Plane
```

The build uses Lean 4.34.1 and the Mathlib revision in `lake-manifest.json`.
The fetch script checks out the SingleFold sources from
[OpenAI’s math repository](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/SingleFold).
We use the existence part of that representation theorem. The `Scalar` and
`Rates` directories adapt results from the two companion projects on the real line.
