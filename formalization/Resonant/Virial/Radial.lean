module
public import Resonant.Virial.Drift

@[expose] public noncomputable section
namespace Corner.Virial
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Counting Physical
variable {A K c a t s : ℝ} {u z : E N} {D : Set (E N)} {U : Family N}
    {f g φ : Field N} {W : Coeff N} {v : Normal} {X : E N → E N}

open Crossing

lemma radial (hs : Regular d U h) (hx : d.atR y (h*s) ∈ d.closed) (W : Coeff N) :
    logD 1 (fun t => jetError d U W 0 t y s) h =
      drift d U h (d.atR y (h*s)) +
        (h*s)*fderiv ℝ (Z d U h) (d.atR y (h*s)) (d.normal y) := by
  let x := d.atR y (h*s)
  let L := fderiv ℝ (Function.uncurry (Z d U)) (h,x)
  have hf : HasFDerivAt (Function.uncurry (Z d U)) L (h,x) :=
    ((hs _ hx).differentiableAt one_ne_zero).hasFDerivAt
  have he : fderiv ℝ (Z d U h) x (d.normal y) = L (0,d.normal y) := by
    have he' := hf.comp x ((hasFDerivAt_const (𝕜 := ℝ) h x).prodMk (hasFDerivAt_id x))
    change fderiv ℝ (Function.uncurry (Z d U) ∘ (fun z => (h,id z))) x _ = _
    erw [he'.fderiv]
    simp
  have hg : HasDerivAt (fun t => d.atR y (t*s)) (s • d.normal y) h := by
    simpa only [one_mul,Data.atR] using!
      (((hasDerivAt_id' h).mul_const s).smul_const (d.normal y)).const_add y
  have ht : HasDerivAt (fun t => jetError d U W 0 t y s) (L (1,s • d.normal y)) h := by
    simpa [Function.comp_def,Function.uncurry,jetError] using
      (hf.comp_hasDerivAt h ((hasDerivAt_id' h).prodMk hg)).sub_const (2*W 0 y s)
  rw [RefBuild.log_one ht.differentiableAt,ht.deriv,drift_eq hs hx,he]
  have he' : (1,s • d.normal y) = ((1,0) : ℝ × E N) + s • (0,d.normal y) := by
    ext <;> simp
  rw [he',map_add,map_smul,smul_eq_mul]
  change h*(L (1,0) + s * L (0,d.normal y)) = h * L (1,0) + _
  ring

lemma radial_bound (he : Expansion v d D U W) :
    ∃ K > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Regular d U h →
      ∀ y ∈ d.surface, ∀ s : ℝ, |h*s| ≤ Real.sqrt h → d.atR y (h*s) ∈ d.closed →
      |drift d U h (d.atR y (h*s)) +
        (h*s)*fderiv ℝ (Z d U h) (d.atR y (h*s)) (d.normal y)| ≤ K*h*(1+s^2) := by
  obtain ⟨K,hK,hb⟩ := he.2.2.2 0 1 0 0
  refine ⟨K,hK,?_⟩
  filter_upwards [hb] with h hb hs y hy s ht hx
  rw [← radial hs hx W]
  simpa only [covNorm,cov,iteratedDeriv_zero,Finset.univ_unique,Finset.sum_singleton,
    Real.sqrt_sq_eq_abs,Nat.zero_add,pow_one,Real.sq_sqrt (by positivity :
      (0:ℝ) ≤ 1+s^2)] using hb y hy s ht

end Corner.Virial
