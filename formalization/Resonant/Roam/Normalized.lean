module
public import Resonant.Roam.Boot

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

structure Excess (l : Filter ι) (S : Set (Data N)) (Λ : ι → Set (E N)) (R : Refs N) (B : ℝ)
    (M : ℕ) (θ : ℝ) (h c : ι → ℝ) (P : ι → Data N) (A : ι → Field N) (b : ι → E N) : Prop where
  small : Tendsto h l (𝓝[>] 0)
  picks : Picks l S P Λ
  member : ∀ᶠ i in l, Member (P i) B M θ (h i) (A i)
  sign : ∀ᶠ i in l, ProfileSign (P i) (Λ i) (A i)
  pos : ∀ᶠ i in l, 0 < c i
  peak : ∀ᶠ i in l, b i ∈ (P i).closed ∧ |c i * diffR R P Λ A h i (b i)| = 1 ∧
    ∀ z ∈ (P i).closed, |c i * diffR R P Λ A h i z| ≤ 1
  rate : Tendsto (fun i => c i*h i^(1+m₀ M θ)) l (𝓝 0)

namespace Excess
variable (H : Excess l S Λ R B M θ h c P A b)
include H

lemma hp : ∀ᶠ i in l, 0 < h i := H.small.eventually eventually_mem_nhdsWithin

lemma small_force (J : Sheet v S R) :
    SmallJets l P (fun i => c i * h i) (resR R P Λ h) := by
  apply J.res_small H.picks H.small (m₀ M θ)
  filter_upwards [H.hp,H.pos,H.rate.eventually (Iio_mem_nhds zero_lt_one)] with i hi hc hr
  rw [abs_of_pos (mul_pos hc hi),← one_div,le_div_iff₀ (by positivity),mul_assoc]
  rw [Real.rpow_add hi,Real.rpow_one] at hr
  exact le_of_lt hr

lemma bounded_gap (J : Sheet v S R) :
    Limited l (fun i => (P i).q (b i) / h i) := by
  obtain ⟨m,hm,C,hC,hw⟩ := J.weights
  have hs := H.small_force J
  have ht := hs.value (H.peak.mono fun _ h => h.1)
  refine ⟨(2+2*B+C)/m,?_⟩
  filter_upwards [H.hp,H.member,H.peak,H.small.eventually hw,H.small.eventually J.smooth,H.picks,
    ht.abs.eventually (Iio_mem_nhds (show |(0:ℝ)| < 1 by simp))] with i hi ha hb hw hs hpi ht
  let w := fun z => c i * diffR R P Λ A h i z
  have hf := Nonlinear.sub_classical ha.1.2.1 (hs _ hpi.1 _ hpi.2).1
  have hdw : ClassicalField (P i) w := times_classical hf _
  have hw' : |w (b i)| = 1 := hb.2.1
  have hle := peak_product (J.geom hpi.1) hb.1 hdw (fun z hz => (hb.2.2 _ hz).trans_eq hw'.symm)
  let k := (A i (b i)-(P i).p (b i)) + (R (P i) (Λ i) (h i) (b i)-(P i).p (b i))
  let r := c i * h i * residual (P i) (R (P i) (Λ i)) (h i) (b i)
  have he : h i^3 * Lap w (b i) = k*w (b i) + h i*r := by
    unfold w diffR seqR k r
    rw [lap_mul _ (hf.1 _ hb.1)]
    linear_combination c i * split_eq (R := R (P i) (Λ i)) (J.geom hpi.1) ha.1 (hs _ hpi.1 _ hpi.2).1 hb.1
  have hsq : w (b i)^2 = 1 := by rw [← sq_abs,hw',one_pow]
  have hr : |w (b i)*r| ≤ 1 := by rw [abs_mul,hw',one_mul]; exact le_of_lt ht
  have hk : k ≤ h i := by
    have hl := mul_nonpos_of_nonneg_of_nonpos (pow_pos hi 3).le hle
    have ht := mul_le_mul_of_nonneg_left (abs_le.mp hr).1 hi.le
    linear_combination hl - w (b i)*he - k*hsq + ht
  have hz := (hw _ hpi.1 _ hpi.2 _ hb.1).1
  unfold weight Z at hz
  have hA := class_lower ha hb.1
  rw [abs_div,abs_of_pos hi,le_div_iff₀ hm]
  have hR' : 2*(R (P i) (Λ i) (h i) (b i)-(P i).p (b i))/h i ≤ 2+2*B := by
    rw [div_le_iff₀ hi]
    unfold k at hk
    linarith
  linarith

lemma bounded (W : Window l P a h) : Bdd l (sample a h c (diffR R P Λ A h)) := by
  intro L
  refine ⟨1,one_pos,?_⟩
  filter_upwards [H.peak,W.inside L] with i hi hx x h
  exact hi.2.2 _ (subset_closure (hx x h))

end Excess

end Corner.Roam
