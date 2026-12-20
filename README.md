# Abbe, Bandeira, Hall 2016, in Lean

A Lean 4 formalization, in progress, of Abbe, Bandeira, Hall (2016), "Exact Recovery in the Stochastic Block Model", <https://doi.org/10.1109/TIT.2015.2490670>.

This paper belongs to the hub [lean4-netsci-statistics](https://github.com/formal-network-science/lean4-netsci-statistics) (The statistics of networks), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

This page is rewritten when the formalization is done.

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## License

Apache-2.0: [LICENSE](LICENSE).
