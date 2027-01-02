module
public import Resonant.Virial.Radial
public import Resonant.Virial.Linear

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

structure Control (d : Data N) (U : Family N) (c C A h : ℝ) : Prop
    extends Lower d U c C h where
  reg : Regular d U h
  inner : 0 < A
  small_h : h ≤ 1
  tube : Real.sqrt h ≤ d.r₀
  high : ∀ x ∈ d.closed, |Z d U h x| + |drift d U h x| ≤ C * weight d h x
  rad : ∀ y ∈ d.surface, ∀ s : ℝ, |h*s| ≤ Real.sqrt h → d.atR y (h*s) ∈ d.closed →
      |drift d U h (d.atR y (h*s)) +
        (h*s)*fderiv ℝ (Z d U h) (d.atR y (h*s)) (d.normal y)| ≤ A*h*(1+s^2)

lemma control (hd : Geometry d) (hu : Reference v d D U) :
    ∃ c > 0, ∃ C > 0, ∃ A > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Control d U c C A h := by
  obtain ⟨c,hc,C,hC,hb⟩ := hu.2.2.1
  obtain ⟨W,hw⟩ := hu.2.2.2.1
  obtain ⟨A,hA,he⟩ := radial_bound hw
  have hr := hd.tube.1
  refine ⟨c,hc,C,hC,A,hA,?_⟩
  filter_upwards [hb,regular hd hu.1,he,Ioo_mem_nhdsGT one_pos,
    Ioo_mem_nhdsGT (show 0 < d.r₀^2 by positivity)] with h hb hs he hh ht
  have hz : ContinuousOn (Z d U h) d.closed :=
    fun _ hx => (hs.space hx).continuousAt.continuousWithinAt
  exact ⟨⟨hd,hh.1,hc,hC,hz,fun _ hx => (hb _ hx).1⟩,hs,hA,hh.2.le,
    (Real.sqrt_le_iff.mpr ⟨hr.le,ht.2.le⟩),fun _ hx => (hb _ hx).2,he hs⟩

lemma Control.short (p : Control d U c C A h) : h ∈ Ioc (0:ℝ) 1 := ⟨p.pos,p.small_h⟩

lemma Control.radial (p : Control d U c C A h) (hx : x ∈ band d)
    (hs : |T.ρ x| ≤ Real.sqrt h) :
    |drift d U h x + T.ρ x * fderiv ℝ (Z d U h) x (gradient T.ρ x)| ≤
      A*h*(1+(T.ρ x/h)^2) := by
  have ht := band_region T hx
  have he : d.atR (T.π x) (h*(T.ρ x/h)) = x := by
    rw [mul_div_cancel₀ _ p.pos.ne']
    exact (T.local_info _ ht).2.2.2.2.1.symm
  rw [normal_distance p.geom ht]
  simpa only [he,mul_div_cancel₀ _ p.pos.ne',(T.local_info _ ht).2.2.2.2.1.symm] using
    p.rad _ (foot_mem ht) (T.ρ x/h) (by rwa [mul_div_cancel₀ _ p.pos.ne']) (he.symm ▸ hx.1)

lemma Control.near (p : Control d U c C A h) (hg : Mask χ K)
    (hx : x ∈ band d) :
    |drift d U h x + fderiv ℝ (Z d U h) x (stretch T χ (Real.sqrt h) x)| ≤
      A*h*(1+(T.ρ x/h)^2) + 2*|T.ρ x/Real.sqrt h| *(C * weight d h x) := by
  let r := Real.sqrt h
  have hr : 0 < r := Real.sqrt_pos.mpr p.pos
  let z := T.ρ x/r
  let g := fderiv ℝ (Z d U h) x (gradient T.ρ x)
  let b := drift d U h x
  have hd : |b| ≤ C * weight d h x :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (p.high x hx.1)
  have ht : |χ z*(b+T.ρ x*g)| ≤ A*h*(1+(T.ρ x/h)^2) := by
    by_cases he : |T.ρ x| ≤ r
    · rw [abs_mul,abs_of_nonneg (hg.lo z)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hg.hi z)).trans (p.radial hx he)
    have hz : 1 ≤ |z| := by
      rw [show z = _ / _ from rfl,abs_div,abs_of_pos hr,le_div_iff₀ hr,one_mul]
      exact (lt_of_not_ge he).le
    rw [hg.out _ hz,zero_mul,abs_zero]
    have := p.inner
    have := p.pos
    positivity
  rw [(stretch_germ (band_region T hx) χ r).eq_of_nhds,map_smul,smul_eq_mul,factor]
  change |b+χ z*T.ρ x*g| ≤ _ + 2*|z| * _
  rw [show b+χ z*T.ρ x*g = χ z*(b+T.ρ x*g)-(χ z-1)*b by ring]
  exact (abs_sub ..).trans (add_le_add ht ((abs_mul ..).le.trans
    (mul_le_mul (hg.close z) hd (abs_nonneg _) (by positivity))))


def pot (A B C : ℝ) := A*(1+B^2)+2*B*C

lemma Control.pot_bound (p : Control d U c C A h) (hb : Bounds T B) (hg : Mask χ K)
    (hx : x ∈ d.closed) :
    |drift d U h x + fderiv ℝ (Z d U h) x (stretch T χ (Real.sqrt h) x)| ≤
      pot A B C * Real.sqrt h * weight d h x ^ 2 := by
  have hr := Real.sqrt_pos.mpr p.pos
  have hw := weight_ge p.pos d x
  have hw' := zero_lt_one.trans_le hw
  have hp := hb.pos
  have hA := p.inner
  have hC := p.large
  unfold pot
  by_cases he : x ∈ band d
  · have ht : 1+(T.ρ x/h)^2 ≤ (1+B^2)*weight d h x ^ 2 := by
      have ht := pow_le_pow_left₀ (abs_nonneg _) (hb.short he p.pos) 2
      rw [sq_abs,mul_pow] at ht
      nlinarith only [ht,hw]
    refine (p.near hg he).trans ?_
    have hs := mul_le_mul
      (mul_le_mul_of_nonneg_left (sqrt_large p.short) hA.le) ht (by positivity) (by positivity)
    have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb.sqrt he p.pos)
      zero_le_two) (mul_pos hC hw').le
    linarith only [hs,hu]
  have hn : x ∉ tsupport (stretch T χ (Real.sqrt h)) :=
    fun h => he (stretch_support T hg hr p.tube h)
  rw [image_eq_zero_of_notMem_tsupport hn,map_zero,add_zero]
  refine (le_add_of_nonneg_left (abs_nonneg _)).trans ((p.high x hx).trans ?_)
  have hs := mul_le_mul_of_nonneg_right (hb.away hx he p.short) (mul_pos hC hw').le
  linarith only [hs,show 0 < C * weight d h x by positivity,
    show 0 < A*(1+B^2)*Real.sqrt h*weight d h x^2 by positivity]

end Corner.Virial
