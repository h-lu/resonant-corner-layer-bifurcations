module
public import Resonant.BoundaryJets.Kernel

@[expose] public noncomputable section
namespace Corner.BoundaryJets
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ}
open Coast Mobile
variable {B : ℕ → Data N} {P Q F : ℕ → E N → E N} {Φ : E N → E N}
  {X : ℕ → E N} {Y W Z : ℕ → Field N} {b : Bool} {m l : ℕ}
  {M : Motion atTop B d P Q}

lemma apply_limit {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {L : ℕ → U →L[ℝ] V} {v : ℕ → U}
    {L₀ : U →L[ℝ] V} {v₀ : U} (h : Tendsto L atTop (𝓝 L₀)) (g : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun i => L i (v i)) atTop (𝓝 (L₀ v₀)) :=
  (show Continuous (fun z : (U →L[ℝ] V) × U => z.1 z.2) by fun_prop).continuousAt.tendsto.comp
    (h.prodMk_nhds g)

lemma Jet.grad_zero (h : Jet B true Y 1) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (hx : ∀ i, X i ∈ (B (σ i)).closed) :
    Tendsto (fun i => fderiv ℝ (Y (σ i)) (X i)) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (h.norm.grad.along hσ hx)

lemma vanish (M : Motion atTop B d P Q) (h : Jet B true Y 1)
    (hl : Control B true (delta Y))
    (ha : ∀ {F Φ}, System M F Φ → Jet B true (acting F Y) 1)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) (hx : ∀ i, X i ∈ d.closed)
    (hx' : x ∈ d.closed) (ht : Tendsto X atTop (𝓝 x)) (T : Tensor N)
    (hT : Tendsto (fun i => Hess (Y (σ i)) (P (σ i) (X i))) atTop (𝓝 T)) : T = 0 := by
  let z := fun i => P (σ i) (X i)
  have hz (i) : z i ∈ (B (σ i)).closed := ((M.coord _).forward _ (hx i)).2.1
  have hr (i) : ContDiffAt ℝ 2 (Y (σ i)) (z i) := (h.reg _ _ (hz i)).of_le (by simp)
  have he (v w : E N) : Tendsto (fun i => Hess (Y (σ i)) (z i) v w) atTop (𝓝 (T v w)) :=
    apply_limit (apply_limit hT tendsto_const_nhds) tendsto_const_nhds
  refine determined M hx' T ?_ ?_ ?_
  · have ht := tendsto_finsetSum Finset.univ (fun j _ => he (standard j) (standard j))
    exact tendsto_nhds_unique_of_eventuallyEq ht (hl.along hσ hz)
      (Eventually.of_forall fun _ => (lap_hess ..).symm)
  · intro v w
    exact tendsto_nhds_unique_of_eventuallyEq (he v w) (he w v)
      (Eventually.of_forall fun i => Hess_symm (hr _) _ _)
  intro F Φ H v
  have hc := H.converges hσ hx hx' ht
  have h₁ := apply_limit ((ha H).grad_zero hσ hz) (tendsto_const_nhds (x := v))
  have h₂ := apply_limit (h.grad_zero hσ hz)
    (apply_limit (hc 1).diff.value (tendsto_const_nhds (x := v)))
  have h₃ := apply_limit (apply_limit hT (tendsto_const_nhds (x := v))) (hc 0).value
  have hu : (0:ℝ) = 0 + T v (Φ x) := tendsto_nhds_unique_of_eventuallyEq h₁ (h₂.add h₃)
    (Eventually.of_forall fun i => d_act (hr i)
      (((H.good (σ i)).smooth _ (hz i)).differentiableAt (by simp)) v)
  simpa using hu.symm

end Corner.BoundaryJets
