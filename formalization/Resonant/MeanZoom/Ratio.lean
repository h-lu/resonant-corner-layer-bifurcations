module
public import Resonant.MeanZoom.Uniform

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
  {R : Refs N} {W : Jets N} {Y : Directions N}

variable (J : Sheet v d S D R)
include J

def ratioField (a : ι → E N) (h r t : ι → ℝ) (P A : ι → Field N) :=
  sample a r (fun i => t i / h i) (fun i => A i - P i)

lemma Sheet.scaled_bdd (H : Ratio l d a h r t) (hP : ∀ᶠ i in l, P i ∈ S) : Bdd l (ratioField a h r t P (seqR d D R P h)) := by
  obtain ⟨_,_,C,hc,hC⟩ := J.weights
  intro L
  obtain ⟨K,hD,hg⟩ := H.gap_jets.bdd L
  refine ⟨C*(1+K),by positivity,?_⟩
  filter_upwards [H.inside L,H.size,H.hp,hg,H.parameter.eventually hC,hP] with i hi ht hh hb hw hp x hx
  let z := a i + r i • x
  have he := (hw _ hp z (subset_closure (hi x hx))).2
  have hd := hb x hx
  change |t i/h i * d.q z| ≤ K at hd
  rw [abs_mul,abs_div,abs_of_pos ht.2.1,abs_of_pos hh] at hd
  change |t i/h i * (baseR d D R (P i) (h i) z - P i z)| ≤ _
  have heq : t i/h i * (baseR d D R (P i) (h i) z - P i z) = t i * zR d D R (P i) (h i) z / 2 := by
    unfold zR Z; rw [show (d.mean (P i)).p = P i from rfl]; ring
  rw [heq,abs_div,abs_mul,abs_of_pos ht.2.1,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have ha : |zR d D R (P i) (h i) z| ≤ C * weight d (h i) z :=
    he
  have hk : t i * weight d (h i) z ≤ 1+K := by
    unfold weight
    rw [mul_add,mul_one,mul_div_left_comm,mul_comm |d.q z|]
    exact add_le_add ht.2.2 hd
  nlinarith [mul_le_mul_of_nonneg_left ha ht.2.1.le,mul_le_mul_of_nonneg_left hk hc.le]

lemma Sheet.residual_jets (H : Ratio l d a h r t) (hP : ∀ᶠ i in l, P i ∈ S) :
    BoundedJets l (sample a r (fun i => t i^3) (resR d D R P h)) := by
  refine (J.res_small hP H.parameter 0 ?_).sample_jets H.toWindow
  filter_upwards [H.size] with i hi
  rw [abs_of_pos (pow_pos hi.2.1 3),Real.rpow_zero,inv_one]
  exact pow_le_one₀ hi.2.1.le hi.2.2



end Corner.MeanZoom
