module
public import Resonant.Slope.Uniform

@[expose] public noncomputable section
namespace Corner.GrowthJets
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
open Physical Outside Nonlinear Folds Reduce Away Locality RankOne Mobile
variable {N : ℕ} {d e : Data N} {x y z : E N} {u w f g φ ψ : Field N}
  {U V : Refs N} {S : Set (Data N)} {v : Normal} {δ : Line}
  {i j k n : ℕ} {a b c h r s t L K C ε : ℝ}
  {ι : Type} {R : Regime ι} {B B' : ι → Base N} {D T T' : ι → Set (E N)}
  {F G : ι → Family N} {Y W : ι → Field N} {α β : ι → ℝ} {I : ι → ℕ}
open Travel
variable {b₀ : Bool} {A : ι → Field N}

lemma slope (hs : SmoothCompactData S) (hb : ∀ᶠ i in R.l, (B i).d ∈ S)
    (hy : Tower R false B Y 2) (h₀ : Bound R true (closed B) Y) (j : Fin N) :
    Bound R true (closed B) (step Y j) := by
  obtain ⟨C,hC,he⟩ := Slope.uniform hs
  obtain ⟨L,hL,hh⟩ := hy.envelope
  refine rapidly.mpr fun K => ?_
  let m := |K| + L + 1
  have hm : 0 < m := by unfold m; positivity
  have ht : Tendsto (fun i => R.h i ^ m) R.l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨R.rpow hm,R.pos.mono fun _ hi => Real.rpow_pos_of_pos hi _⟩
  filter_upwards [hb,hy.reg,hh,rapidly.mp h₀ (K+1+m),ht.eventually he,R.scale,
    R.down.eventually (small_product (2*C) one_pos)] with i hi hr hj h₀ he hp hc x hx
  have hp₀ := hp.1
  have hd := he _ hi _ hr _ _ (by positivity : 0 < R.h i ^ (K+1+m))
    (by positivity : 0 < R.h i ^ (-L)) h₀ (hj _ (by decide : 1 ≤ 2)) (hj _ le_rfl) x hx
  have he' : ‖standard j‖ = 1 := by simp [standard]
  have hq := (fderiv ℝ (Y i) x).le_opNorm (standard j)
  rw [he',mul_one,Real.norm_eq_abs] at hq
  refine hq.trans (hd.trans ?_)
  rw [Real.rpow_add hp₀, mul_div_cancel_right₀ _ (by positivity : R.h i^m ≠ 0),
    ← Real.rpow_add hp₀ m]
  have hl := Real.rpow_le_rpow_of_exponent_ge hp₀ hp.2
    (by unfold m; linarith [le_abs_self K] : K+1 ≤ m + -L)
  rw [Real.rpow_add_one hp₀.ne'] at hl ⊢
  linarith only [mul_le_mul_of_nonneg_left hl hC.le,
    mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hp₀.le K)]

lemma interpolate (hs : SmoothCompactData S) (hb : ∀ᶠ i in R.l, (B i).d ∈ S)
    (hy : ∀ k, Tower R false B Y k) (h₀ : Bound R true (closed B) Y) (k : ℕ) :
    Tower R true B Y k := by
  induction k generalizing Y with
  | zero => exact of_value (hy 0).reg h₀
  | succ k ih =>
    refine Tower.assemble (hy 0).reg h₀ fun j => ?_
    exact ih (fun m => (hy (m+1)).diff j) (slope hs hb (hy 2) h₀ j)

lemma Tower.spatial (h : Tower R true B Y k) (K : ℝ) :
    ∀ᶠ i in R.l, SpatialBound (B i).d.closed (Y i) k (R.h i ^ K) :=
  over_iff.mp (h.bound k le_rfl K)

end Corner.GrowthJets
