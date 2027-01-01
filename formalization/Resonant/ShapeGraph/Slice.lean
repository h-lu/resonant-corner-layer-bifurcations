module
public import Resonant.ShapeGraph.Centers

@[expose] public noncomputable section
namespace Corner.ShapeGraph
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : ℝ → Line} {f g : Line} {a b x y h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
open Centers
variable {K : Set ℝ} {H : Line} {U : ℝ → Levels} {Y : ℝ → Cylinder}
  {W : ℝ → Traveling} {P : Revolution} {σ τ : Bool} {l k d q : ℕ} {z u w : ℝ}
variable {J D : Set ℝ}


lemma near_mono (h : ℝ) (h₁ : c ≤ C) (he : NearEnergy v M L c h n m) :
    NearEnergy v M L C h n m := by
  refine ⟨he.1,?_⟩
  rcases he.2 with hi|⟨s,hi⟩
  · exact .inl (hi.trans h₁)
  exact .inr ⟨s,hi.trans h₁⟩

lemma expansion (he : TorusExpansion v K Y U W) (hx : x ∈ K) :
    ∃ c > 0, WaveExpansion v (Y x) (U x) (W x) (fun _ _ _ => 0) c := by
  obtain ⟨c,hc,T,ht,hu⟩ := he {x} isCompact_singleton (singleton_subset_iff.mpr hx)
  refine ⟨c,hc,fun l => T l x,?_,?_⟩
  · intro l k hk
    obtain ⟨h₁,h₂⟩ := ht.1 l x rfl k hk
    exact ⟨h₁,fun z w => (h₂ z w).comp (f := fun p => (x,p)) (k,z,w)
      (contDiffAt_const.prodMk contDiffAt_id)⟩
  intro i j J
  obtain ⟨b,hb,hg⟩ := hu i j 0 0 J
  refine ⟨b,hb,?_⟩
  filter_upwards [hg] with h hh n m hn hm
  have hp := (hh x rfl n m hn hm).2
  simp only [iteratedDeriv_zero,Real.exp_zero,mul_one] at hp
  simp only [← sub_sub]
  exact hp

lemma weaker {p : PhaseFamily} (he : WaveExpansion v M L ψ p C) (hc : c ≤ C) :
    WaveExpansion v M L ψ p c := by
  obtain ⟨T,ht,hu⟩ := he
  refine ⟨T,ht,fun i j J => ?_⟩
  obtain ⟨b,hb,hg⟩ := hu i j J
  exact ⟨b,hb,hg.mono fun h hh n m hn => hh n m (near_mono h hc hn)⟩


end Corner.ShapeGraph
