module
public import Resonant.Cluster.Varying

public section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical
set_option autoImplicit false
variable {N : ℕ}

theorem boundedClusters (v : Normal) (hv : Calibrated v) (d : Data N) (hd : Geometry d)
    (D : Set (E N)) (hD : Label d D) (U : Family N) (hU : Reference v d D U)
    (b : Field N) (c : Line) (hb : Multiplier d b c) (H : ℕ → ℝ) (hh : Down H)
    (k : ℕ → ℕ) (hk : ∃ K, ∀ i, k i ≤ K) (L : ℝ) (hL : 0 < L) :
    (Clusters d U b c H k L →
      ClusterGraphs d U b c H k (fun i => Icc (-((H i)^L)/2) ((H i)^L/2)) true) ∧
    (∀ S, FixedClusters d U b c H k L S → ClusterGraphs d U b c H k S false) := by
  -- Both window constructions work for any exponent once the gap is given.
  clear hL
  let B : Folds.Base N := ⟨d,hd⟩
  let β : Cluster.Weight B := ⟨b,hb.1,hb.2.1⟩
  have E₀ : Cluster.Setting β U c := ⟨⟨v,D,hv,hD,hU⟩,hb⟩
  obtain ⟨K,hK⟩ := hk
  let dim := fun i => (⟨k i,Nat.lt_succ_of_le (hK i)⟩ : Fin (K+1))
  exact Cluster.both_graphs (L := L) dim hh E₀

end Corner
