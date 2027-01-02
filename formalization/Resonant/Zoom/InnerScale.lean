module
public import Resonant.Zoom.Weighted

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped Classical ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e a : E N} {r s : ℝ} {f g u : Field N} {Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A P Q : ι → Field N}

open Outside
variable {U : Ultrafilter ι} {b a : ι → E N} {r h c : ι → ℝ}

variable {B θ : ℝ} {M : ℕ}

variable {v : Normal} {κ C ρ : ℝ} {D' : Set (E N)} {R : Family N}



def factor (s : ℝ) (n : ℕ) (t w : ℝ) := w^n / t^(1+s)
def length (t w : ℝ) := w⁻¹*t

namespace Window
variable (W : Window l d a h)
include W

lemma factor_mid (s : ℝ) (n : ℕ) :
    Moderate l h (fun i => factor s n (h i) (wt d a h i)) := by
  obtain ⟨K,hK⟩ := (W.moderate.pow n W.small).mul (Moderate.rpow W.small (-(1+s))) W.small
  refine ⟨K,?_⟩
  filter_upwards [hK,W.pos] with i hi hp
  rwa [factor,div_eq_mul_inv,← Real.rpow_neg hp.le]

lemma inv_mem : ∀ᶠ i in l, (wt d a h i)⁻¹ ∈ Ioc 0 1 := by
  filter_upwards [W.pos] with i hi
  have hw : 1 ≤ wt d a h i := weight_ge _ _ hi
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le hw),inv_le_one_of_one_le₀ hw⟩

lemma inner : Ratio l d a h (fun i => length (h i) (wt d a h i))
    (fun i => (wt d a h i)⁻¹) := by
  have ht : Tendsto (fun i => length (h i) (wt d a h i)) l (𝓝[>] 0) := by
    have hp : ∀ᶠ i in l, 0 < length (h i) (wt d a h i) :=
      (W.inv_mem.and W.pos).mono fun _ hi => mul_pos hi.1.1 hi.2
    refine tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero' (hp.mono fun _ hi => hi.le) ?_ W.zero,hp⟩
    filter_upwards [W.inv_mem,W.pos] with i hi hp
    exact mul_le_of_le_one_left hp.le hi.2
  refine ⟨⟨W.geom,ht,?_⟩,W.small,W.inv_mem.mono fun _ hi => ⟨rfl,hi⟩,⟨1,?_⟩⟩
  · intro L
    filter_upwards [W.inside L,W.inv_mem] with i hi hp x hx
    rw [length,mul_comm,mul_smul]
    apply hi
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hp.2).trans hx
  · filter_upwards [W.pos,W.inv_mem] with i hp hi
    rw [abs_mul,abs_div,abs_of_pos hi.1,abs_of_pos hp,div_mul_eq_mul_div,mul_div_assoc]
    rw [wt,inv_mul_le_iff₀ (zero_lt_one.trans_le (weight_ge d (a i) hp)),mul_one]
    exact le_add_of_nonneg_left zero_le_one

end Window

namespace Tight
variable (H : Tight l d R s h A) (W : Window l d a h) (hR : Reference v d D' R)
include H W hR

lemma weighted (n : ℕ) :
    Bdd l (sample a h (fun i => factor s n (h i) (wt d a h i)) (error R A h)) := by
  induction n with
  | zero =>
    intro L
    refine ⟨1,one_pos,?_⟩
    filter_upwards [W.pos,W.inside L,H.close] with i hp hi he x hx
    rw [sample,zoom,factor,pow_zero,one_div,abs_mul,abs_of_pos (by positivity :
      0 < (h i^(1+s))⁻¹),← div_eq_inv_mul,div_le_one (by positivity)]
    exact he _ (subset_closure (hi _ hx))
  | succ n ih =>
    have he : (fun i => factor s (n+1) (h i) (wt d a h i)) =
        fun i => factor s n (h i) (wt d a h i)*wt d a h i := by
      funext i
      rw [factor,factor,pow_succ,div_mul_eq_mul_div]
    rw [he]
    exact H.improved W hR (W.factor_mid s n) ih

lemma inner_jets (n : ℕ) :
    BoundedJets l (sample a (fun i => length (h i) (wt d a h i))
      (fun i => factor s n (h i) (wt d a h i)) (error R A h)) := by
  have hp : ∀ᶠ i in l, 0 < wt d a h i := W.pos.mono fun _ hi =>
    zero_lt_one.trans_le (weight_ge _ _ hi)
  refine W.inner.error_jets hR H.solves ?_ ⟨1,?_⟩
    ((W.factor_mid s n).force H.small hR.2.1 W.inv_mem) ?_
  · filter_upwards [W.pos,hp] with i hi hw
    unfold factor; positivity
  · filter_upwards [W.inv_mem,hp,H.small.eventually (Ioo_mem_nhdsGT one_pos)] with i hi hw hh
    have ht := hh.1
    have h1 : h i^(1+s) ≤ h i := by
      simpa using Real.rpow_le_rpow_of_exponent_ge ht hh.2.le
        (show (1:ℝ) ≤ 1+s from le_add_of_nonneg_right H.pos.le)
    have h2 : 1 ≤ wt d a h i^n := one_le_pow₀ (weight_ge d _ ht)
    rw [factor,abs_of_pos (by positivity : 0 < (wt d a h i)⁻¹ / h i / (wt d a h i^n/h i^(1+s))),
      div_le_one (by positivity),div_le_div_iff₀ ht (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) hi.2).trans (h1.trans
      (le_mul_of_one_le_left ht.le h2))
  · intro L
    obtain ⟨C,hc,hC⟩ := H.weighted W hR n L
    refine ⟨C,hc,?_⟩
    filter_upwards [W.inv_mem,hC] with i hi hc x hx
    have he := hc ((wt d a h i)⁻¹ • x) (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hi.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hi.2).trans hx)
    simpa only [sample,zoom,length,mul_comm (wt d a h i)⁻¹,mul_smul] using he

end Tight


end Corner.Zoom

