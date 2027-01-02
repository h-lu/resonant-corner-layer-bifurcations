module
public import Resonant.Virial.Bounds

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
open RefBuild Outside
variable {T : Collar d} {χ : Line} {B : ℝ}

lemma Bounds.short (hb : Bounds T B) (hx : x ∈ band d) (hh : 0 < h) :
    |T.ρ x/h| ≤ B * weight d h x := by
  rw [abs_div,abs_of_pos hh,weight,mul_add,mul_one,← mul_div_assoc]
  exact (div_le_div_of_nonneg_right (hb.near _ hx) hh.le).trans (le_add_of_nonneg_left hb.pos.le)

lemma Bounds.sqrt (hb : Bounds T B) (hx : x ∈ band d) (hh : 0 < h) :
    |T.ρ x/Real.sqrt h| ≤ B * (Real.sqrt h * weight d h x) := by
  have hr := Real.sqrt_pos.mpr hh
  have he : T.ρ x / Real.sqrt h = Real.sqrt h * (T.ρ x / h) := by
    field_simp
    rw [Real.sq_sqrt hh.le]
  rw [he,abs_mul,abs_of_pos hr,mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (hb.short hx hh) hr.le

lemma sqrt_large (hh : h ∈ Ioc (0:ℝ) 1) : h ≤ Real.sqrt h := by
  nlinarith [hh.1,hh.2,Real.sq_sqrt hh.1.le,Real.sqrt_nonneg h]

lemma Bounds.raw (hb : Bounds T B) (hx : x ∈ band d) (hh : h ∈ Ioc (0:ℝ) 1) :
    |T.ρ x| ≤ B * (Real.sqrt h * weight d h x) := by
  have hq := zero_le_one.trans (weight_ge hh.1 d x)
  have hp := hb.short hx hh.1
  rw [abs_div,abs_of_pos hh.1,div_le_iff₀ hh.1] at hp
  exact hp.trans ((mul_le_mul_of_nonneg_left (sqrt_large hh)
    (mul_nonneg hb.pos.le hq)).trans_eq (by ring))

lemma Bounds.away (hb : Bounds T B) (hx : x ∈ d.closed) (he : x ∉ band d)
    (hh : h ∈ Ioc (0:ℝ) 1) : 1 ≤ B * (Real.sqrt h * weight d h x) := by
  refine (hb.far _ hx he).trans (mul_le_mul_of_nonneg_left ?_ hb.pos.le)
  have ht := hh.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sqrt_large hh)
    (zero_le_one.trans (weight_ge ht d x)))
  rw [weight,mul_add,mul_one,mul_div_cancel₀ _ ht.ne']
  exact le_add_of_nonneg_left ht.le

def lin (B K : ℝ) := B*(B+(2+K))

lemma lin_pos (hb : 0 < B) (hk : 0 < K) : 0 < lin B K := by unfold lin; positivity

lemma Bounds.error (hb : Bounds T B) (hg : Mask χ K) (hx : x ∈ band d)
    (hh : h ∈ Ioc (0:ℝ) 1) :
    |factor χ (Real.sqrt h) (T.ρ x)| * B + |change χ (T.ρ x/Real.sqrt h) - 1| ≤
      lin B K * (Real.sqrt h * weight d h x) := by
  have hk := hg.pos
  refine (add_le_add
    (mul_le_mul_of_nonneg_right ((hg.factor_le _ _).trans (hb.raw hx hh)) hb.pos.le)
    ((hg.slope _).trans (mul_le_mul_of_nonneg_left (hb.sqrt hx hh.1)
      (by positivity : 0 ≤ 2+K)))).trans_eq ?_
  unfold lin; ring

lemma Bounds.div (hd : Geometry d) (hb : Bounds T B) (hg : Mask χ K)
    (hx : x ∈ d.closed) (hh : h ∈ Ioc (0:ℝ) 1) (ht : Real.sqrt h ≤ d.r₀) :
    |divergence (stretch T χ (Real.sqrt h)) x - 1| ≤ lin B K * (Real.sqrt h * weight d h x) := by
  by_cases he : x ∈ band d
  · rw [trace_eq hd hg (band_region T he),add_sub_assoc]
    refine (abs_add_le ..).trans (le_trans ?_ (hb.error hg he hh))
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hb.trace _ he) (abs_nonneg _)) le_rfl
  have hn : x ∉ tsupport (stretch T χ (Real.sqrt h)) :=
    fun h => he (stretch_support T hg (Real.sqrt_pos.mpr hh.1) ht h)
  simp only [divergence,fderiv_of_notMem_tsupport ℝ hn,zero_apply,
    PiLp.zero_apply,Finset.sum_const_zero,zero_sub,abs_neg,abs_one]
  have hB := hb.pos
  have hh' := hg.pos
  have hl : B ≤ lin B K := le_mul_of_one_le_right hB.le (by linarith)
  exact (hb.away hx he hh).trans (mul_le_mul_of_nonneg_right hl
    (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans (weight_ge hh.1 _ _))))

end Corner.Virial
