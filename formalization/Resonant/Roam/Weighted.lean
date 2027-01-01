module
public import Resonant.Roam.Powers

@[expose] public noncomputable section
namespace Corner.Roam
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Data N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ t ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A F : ι → Field N} {P : ι → Data N}
  {Φ Ψ : ι → E N → E N} {L : ι → Set (E N)}
  {Λ : ι → Set (E N)} {b a : ι → E N} {r h c : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {Y : Directions N}

namespace Tight
variable (H : Tight l S Λ R s h P A) (W : Window l P a h) (J : Sheet v S R)

include H W J

lemma potential (L : ℝ) :
    ∃ m > 0, ∃ C > 0, ∀ᶠ i in l, ∀ x, ‖x‖ ≤ L →
      m*wt P a h i - C ≤ field a h P A i x + field a h P (seqR R P Λ h) i x := by
  obtain ⟨m,hm,C,hC,hZ⟩ := J.weights
  obtain ⟨K,hK,hk⟩ := W.change L
  refine ⟨m,hm,C+m*K+1,by positivity,?_⟩
  filter_upwards [W.inside L,W.pos,H.coarse,H.small.eventually hZ,hk,H.picks] with i hi hh he hz hk hpi x hx
  let z := a i + h i • x
  have hcl : z ∈ (P i).closed := subset_closure (hi x hx)
  have h1 := (hz _ hpi.1 _ hpi.2 z hcl).1
  have h2 := (abs_le.mp (he _ hcl)).1
  have h3 := mul_le_mul_of_nonneg_left (hk x hx) hm.le
  have h4 : -(1:ℝ) ≤ (A i z - seqR R P Λ h i z)/h i := by
    rw [le_div_iff₀ hh,neg_one_mul]
    exact h2
  have heq : field a h P A i x + field a h P (seqR R P Λ h) i x =
      Z (P i) (R (P i) (Λ i)) (h i) z + (A i z-seqR R P Λ h i z)/h i := by
    simp only [field,sample,zoom,Pi.sub_apply,z,Z,seqR]
    ring
  rw [heq]
  change m * weight (P i) (h i) (a i) - _ ≤ _
  change m * weight (P i) (h i) (a i) ≤ m * (weight (P i) (h i) z + K) at h3
  linarith

lemma improved (hc : Moderate l h c) (hb : Bdd l (sample a h c (diffR R P Λ A h))) :
    Bdd l (sample a h (fun i => c i * wt P a h i) (diffR R P Λ A h)) := by
  intro L
  let u := sample a h c (diffR R P Λ A h)
  obtain ⟨m,hm,K,hD,hp⟩ := H.potential W J (L+1)
  obtain ⟨C,hC,hb⟩ := hb (L+1)
  have hf : SmallJets l P (fun i => c i*h i) (resR R P Λ h) := by
    simpa only [one_pow,mul_one] using J.force hc H.small H.picks (t := fun _ => 1)
      (Eventually.of_forall fun _ => ⟨one_pos,le_rfl⟩)
  refine ⟨(C*(2*N)+(K*C+1))/m,by positivity,?_⟩
  filter_upwards [hb,hp,W.pos,W.inside (L+1),H.solves,H.small.eventually J.smooth,H.picks,
    hf.2 0 1 one_pos] with i hi hp hh hw hu hr hpi he x hx
  have ht : 0 < wt P a h i := zero_lt_one.trans_le (weight_ge (P i) _ hh)
  have hv : m * wt P a h i * |u i x| ≤ C*(2*N)+(K*C+1) := by
    apply unit_gain hC (mul_pos hm ht) (by positivity)
    intro z hz
    have hx' := (norm_add_le x z).trans (add_le_add hx hz)
    have hin := hw _ hx'
    have hf := Nonlinear.sub_classical hu.2.1 (hr _ hpi.1 _ hpi.2).1
    refine ⟨contDiffAt_const.mul ((hf.1 _ (subset_closure hin)).comp
      (f := fun q => a i+h i • q) (x+z) (by fun_prop)),hi _ hx',?_⟩
    intro e he' he0
    have hr' := he _ (subset_closure hin)
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,← abs_mul] at hr'
    have h1 := (abs_le.mp (show
        |e*(c i*h i*resR R P Λ h i (a i+h i • (x+z)))| ≤ 1 by
      rw [abs_mul,he',one_mul]; exact hr')).1
    have h2 := mul_le_mul_of_nonneg_right (hp _ hx') he0.le
    have h3 : e * u i (x+z) ≤ C :=
      (le_abs_self _).trans (by rw [abs_mul,he',one_mul]; exact hi _ hx')
    have h4 := diff_lap (c := c) (Λ := Λ) (R := R) (t := fun _ => 1) (J.geom hpi.1)
      (one_mul _).symm hu (hr _ hpi.1 _ hpi.2).1 hin
    simp only [ratioField,one_div,one_mul,one_pow,mul_one] at h4
    change Lap (u i) (x+z) =
      (field a h P A i (x+z) + field a h P (seqR R P Λ h) i (x+z))*u i (x+z) + _ at h4
    rw [h4]
    linarith [mul_le_mul_of_nonneg_left h3 hD.le]
  have heq : sample a h (fun i => c i * wt P a h i) (diffR R P Λ A h) i x =
      wt P a h i * u i x := by unfold u sample; ring
  rw [heq,abs_mul,abs_of_pos ht,le_div_iff₀ hm,mul_comm,← mul_assoc]
  exact hv

end Tight

namespace Tight
variable (H : Tight l S Λ R s h P A) (W : Window l P a h) (J : Sheet v S R)
include H W J

lemma weighted (n : ℕ) :
    Bdd l (sample a h (fun i => factor s n (h i) (wt P a h i)) (diffR R P Λ A h)) := by
  induction n with
  | zero =>
    intro L
    refine ⟨1,one_pos,?_⟩
    filter_upwards [W.pos,W.inside L,H.close] with i hp hi he x hx
    rw [sample,zoom,factor,pow_zero,one_div,abs_mul,abs_of_pos (by positivity :
      0 < (h i^(1+s))⁻¹),← div_eq_inv_mul,div_le_one (by positivity)]
    exact he _ (subset_closure (hi _ hx))
  | succ n ih =>
    have he : (fun i => factor s (n+1) (h i) (wt P a h i)) =
        fun i => factor s n (h i) (wt P a h i)*wt P a h i := by
      funext i
      rw [factor,factor,pow_succ,div_mul_eq_mul_div]
    rw [he]
    exact H.improved W J (W.factor_mid s n) ih

lemma inner_jets (n : ℕ) :
    BoundedJets l (sample a (fun i => length (h i) (wt P a h i))
      (fun i => factor s n (h i) (wt P a h i)) (diffR R P Λ A h)) := by
  have hp : ∀ᶠ i in l, 0 < wt P a h i := W.pos.mono fun _ hi =>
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
    have h2 : 1 ≤ wt P a h i^n := one_le_pow₀ (weight_ge (P i) _ ht)
    rw [factor,abs_of_pos (by positivity : 0 < (wt P a h i)⁻¹ / h i / (wt P a h i^n/h i^(1+s))),
      div_le_one (by positivity),div_le_div_iff₀ ht (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) hi.2).trans (h1.trans
      (le_mul_of_one_le_left ht.le h2))
  · intro L
    obtain ⟨C,hc,hC⟩ := H.weighted W J n L
    refine ⟨C,hc,?_⟩
    filter_upwards [W.inv_mem,hC] with i hi hc x hx
    have he := hc ((wt P a h i)⁻¹ • x) (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hi.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hi.2).trans hx)
    simpa only [sample,zoom,length,mul_comm (wt P a h i)⁻¹,mul_smul] using he

end Tight

end Corner.Roam
