module
public import Resonant.BoundaryJets.Gain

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

structure Input (d : Data N) (f : Field N) (k : ℕ) (C : ℝ) : Prop where
  regular : Smooth d.closed f
  neumann : Neumann d f
  field : ∀ j ≤ k, SpatialBound d.closed f j C
  lap : ∀ j ≤ k, SpatialBound d.closed (Lap f) j C

lemma scale_norm (h : ContDiffAt ℝ ∞ f x) (hs : 0 < s) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (s • f) x‖ = s * ‖iteratedFDeriv ℝ j f x‖ := by
  rw [iteratedFDeriv_const_smul_apply (h.of_le (by simp)),norm_smul,Real.norm_of_nonneg hs.le]

lemma Input.scale (h : Input d f k C) (hd : Geometry d) (hs : 0 < s) (he : s*C ≤ K) :
    Input d (s • f) k K := by
  have hf : ClassicalField d f := ⟨fun x hx => (h.regular x hx).of_le (by simp),h.neumann⟩
  have hr : Smooth d.closed (s • f) := fun _ hx => contDiffAt_const.smul (h.regular _ hx)
  refine ⟨hr,(Reflecting.classical_scale hf s).2,?_,?_⟩
  · intro j hj x hx
    rw [scale_norm (h.regular x hx) hs]
    exact (mul_le_mul_of_nonneg_left (h.field j hj x hx) hs.le).trans he
  intro j hj x hx
  have heq : iteratedFDeriv ℝ j (Lap (s • f)) x = iteratedFDeriv ℝ j (s • Lap f) x :=
    on_closure hd hx (Zoom.lap_inf (hr x hx)) (contDiffAt_const.smul
      (Zoom.lap_inf (h.regular x hx))) (eventually_mem_nhdsWithin.mono fun _ hy =>
        Zoom.lap_mul s (hf.1 _ (subset_closure hy))) j
  rw [heq,scale_norm (Zoom.lap_inf (h.regular x hx)) hs]
  exact (mul_le_mul_of_nonneg_left (h.lap j hj x hx) hs.le).trans he

structure Saturated (d : Data N) (f : Field N) (k : ℕ) (C : ℝ) : Prop extends Input d f k C where
  bound : SpatialBound d.closed f (k+1) 1
  attains : ∃ x ∈ d.closed, ‖iteratedFDeriv ℝ (k+1) f x‖ = 1

lemma normalize (hd : Geometry d) (h : Input d f k C) (hC : 0 < C) (hK : 0 < K)
    (hh : ¬ SpatialBound d.closed f (k+1) (K*C)) :
    ∃ g, Saturated d g k K⁻¹ := by
  unfold SpatialBound at hh
  push Not at hh
  obtain ⟨y,hy,he⟩ := hh
  let L := fun x => ‖iteratedFDeriv ℝ (k+1) f x‖
  have hc : ContinuousOn L d.closed := fun z hz =>
    ((h.regular _ hz).continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt
  obtain ⟨x,hx,hmax⟩ := hd.compact.exists_isMaxOn ⟨y,hy⟩ hc
  have ht : K*C < L x := he.trans_le (hmax hy)
  have hp : 0 < L x := (mul_pos hK hC).trans ht
  have hh : (L x)⁻¹*C ≤ K⁻¹ := by
    rw [inv_mul_le_iff₀ hp,← div_eq_mul_inv,le_div_iff₀ hK,mul_comm]
    exact ht.le
  refine ⟨(L x)⁻¹ • f,h.scale hd (inv_pos.mpr hp) hh,?_,x,hx,?_⟩
  · intro z hz
    rw [scale_norm (h.regular z hz) (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
    exact hmax hz
  rw [scale_norm (h.regular x hx) (inv_pos.mpr hp)]
  exact inv_mul_cancel₀ hp.ne'

end Corner.BoundaryJets
