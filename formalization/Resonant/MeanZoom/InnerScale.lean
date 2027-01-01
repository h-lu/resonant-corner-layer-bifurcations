module
public import Resonant.MeanZoom.Weighted

@[expose] public noncomputable section
namespace Corner.MeanZoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Field N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A P Q : ι → Field N}
  {b a : ι → E N} {r h c t : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {Y : Directions N}


namespace Tight
variable (H : Tight l d S D R s h P A) (W : Window l d a h) (J : Sheet v d S D R)
include H W J

lemma weighted (n : ℕ) :
    Bdd l (sample a h (fun i => factor s n (h i) (wt d a h i)) (diffR d D R P A h)) := by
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
    exact H.improved W J (W.factor_mid s n) ih

lemma inner_jets (n : ℕ) :
    BoundedJets l (sample a (fun i => length (h i) (wt d a h i))
      (fun i => factor s n (h i) (wt d a h i)) (diffR d D R P A h)) := by
  have hp : ∀ᶠ i in l, 0 < wt d a h i := W.pos.mono fun _ hi =>
    zero_lt_one.trans_le (weight_ge _ _ hi)
  refine J.error_jets W.inner H.picks H.solves ?_ ⟨1,?_⟩
    (J.force (W.factor_mid s n) H.small H.picks W.inv_mem) ?_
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
    obtain ⟨C,hc,hC⟩ := H.weighted W J n L
    refine ⟨C,hc,?_⟩
    filter_upwards [W.inv_mem,hC] with i hi hc x hx
    have he := hc ((wt d a h i)⁻¹ • x) (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hi.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hi.2).trans hx)
    simpa only [sample,zoom,length,mul_comm (wt d a h i)⁻¹,mul_smul] using he

end Tight




end Corner.MeanZoom
