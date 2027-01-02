module
public import Resonant.MeanZoom.Powers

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

lemma potential (L : ℝ) :
    ∃ m > 0, ∃ C > 0, ∀ᶠ i in l, ∀ x, ‖x‖ ≤ L →
      m*wt d a h i - C ≤ field a h P A i x + field a h P (seqR d D R P h) i x := by
  obtain ⟨m,hm,C,hC,hZ⟩ := J.weights
  obtain ⟨K,hK,hk⟩ := W.change L
  refine ⟨m,hm,C+m*K+1,by positivity,?_⟩
  filter_upwards [W.inside L,W.pos,H.coarse,H.small.eventually hZ,hk,H.picks] with i hi hh he hz hk hpi x hx
  let z := a i + h i • x
  have hcl : z ∈ d.closed := subset_closure (hi x hx)
  have h1 := (hz _ hpi z hcl).1
  have h2 := (abs_le.mp (he _ hcl)).1
  have h3 := mul_le_mul_of_nonneg_left (hk x hx) hm.le
  have h4 : -(1:ℝ) ≤ (A i z - seqR d D R P h i z)/h i := by
    rw [le_div_iff₀ hh,neg_one_mul]
    exact h2
  have heq : field a h P A i x + field a h P (seqR d D R P h) i x =
      zR d D R (P i) (h i) z + (A i z-seqR d D R P h i z)/h i := by
    simp only [field,sample,zoom,Pi.sub_apply,z,zR,Z,seqR,show (d.mean (P i)).p = P i from rfl]
    ring
  rw [heq]
  change m * weight d (h i) (a i) - _ ≤ _
  change m * weight d (h i) (a i) ≤ m * (weight d (h i) z + K) at h3
  linarith

lemma improved (hc : Moderate l h c) (hb : Bdd l (sample a h c (diffR d D R P A h))) :
    Bdd l (sample a h (fun i => c i * wt d a h i) (diffR d D R P A h)) := by
  intro L
  let u := sample a h c (diffR d D R P A h)
  obtain ⟨m,hm,K,hD,hp⟩ := H.potential W J (L+1)
  obtain ⟨C,hC,hb⟩ := hb (L+1)
  have hf : SmallJets l d (fun i => c i*h i) (resR d D R P h) := by
    simpa only [one_pow,mul_one] using J.force hc H.small H.picks (t := fun _ => 1)
      (Eventually.of_forall fun _ => ⟨one_pos,le_rfl⟩)
  refine ⟨(C*(2*N)+(K*C+1))/m,by positivity,?_⟩
  filter_upwards [hb,hp,W.pos,W.inside (L+1),H.solves,H.small.eventually J.smooth,H.picks,
    hf.2 0 1 one_pos] with i hi hp hh hw hu hr hpi he x hx
  have ht : 0 < wt d a h i := zero_lt_one.trans_le (weight_ge d _ hh)
  have hv : m * wt d a h i * |u i x| ≤ C*(2*N)+(K*C+1) := by
    apply unit_gain hC (mul_pos hm ht) (by positivity)
    intro z hz
    have hx' := (norm_add_le x z).trans (add_le_add hx hz)
    have hin := hw _ hx'
    have hf := Nonlinear.sub_classical hu.2.1 (hr _ hpi).1
    refine ⟨contDiffAt_const.mul ((hf.1 _ (subset_closure hin)).comp
      (f := fun q => a i+h i • q) (x+z) (by fun_prop)),hi _ hx',?_⟩
    intro e he' he0
    have hr' := he _ (subset_closure hin)
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,← abs_mul] at hr'
    have h1 := (abs_le.mp (show
        |e*(c i*h i*resR d D R P h i (a i+h i • (x+z)))| ≤ 1 by
      rw [abs_mul,he',one_mul]; exact hr')).1
    have h2 := mul_le_mul_of_nonneg_right (hp _ hx') he0.le
    have h3 : e * u i (x+z) ≤ C :=
      (le_abs_self _).trans (by rw [abs_mul,he',one_mul]; exact hi _ hx')
    have h4 := diff_lap (c := c) (D := D) (R := R) (t := fun _ => 1) (J.geom hpi)
      (one_mul _).symm hu (hr _ hpi).1 hin
    simp only [ratioField,one_div,one_mul,one_pow,mul_one] at h4
    change Lap (u i) (x+z) =
      (field a h P A i (x+z) + field a h P (seqR d D R P h) i (x+z))*u i (x+z) + _ at h4
    rw [h4]
    linarith [mul_le_mul_of_nonneg_left h3 hD.le]
  have heq : sample a h (fun i => c i * wt d a h i) (diffR d D R P A h) i x =
      wt d a h i * u i x := by unfold u sample; ring
  rw [heq,abs_mul,abs_of_pos ht,le_div_iff₀ hm,mul_comm,← mul_assoc]
  exact hv

end Tight




end Corner.MeanZoom
