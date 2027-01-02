module
public import Resonant.Roam.Reference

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

variable {t : ι → ℝ}

/-- A physical length r = t h. The factor t may tend to zero in the outer part of the tube. -/
structure Ratio (l : Filter ι) (P : ι → Data N) (a : ι → E N) (h r t : ι → ℝ) : Prop extends
    Window l P a r where
  parameter : Tendsto h l (𝓝[>] 0)
  size : ∀ᶠ i in l, r i = t i * h i ∧ t i ∈ Ioc 0 1
  gap : Limited l (fun i => t i / h i * (P i).q (a i))

lemma View.ratio (V : View l P d a h y) :
    Ratio l P a h h (fun _ => 1) :=
  { V.window with parameter := V.small
                  size := Eventually.of_forall fun i => by simp
                  gap := ⟨0,V.center.mono fun i hi => by simp [hi.2]⟩ }

namespace Ratio
variable (H : Ratio l P a h r t)
include H

lemma hp : ∀ᶠ i in l, 0 < h i := H.parameter.eventually eventually_mem_nhdsWithin

lemma small_t : Limited l t :=
  ⟨1,H.size.mono fun _ hi => (abs_of_pos hi.2.1).trans_le hi.2.2⟩

lemma gap_jets : BoundedJets l (sample a r (fun i => t i / h i) (fun i => (P i).q)) := by
  refine H.toWindow.oscillation ⟨1,?_⟩ H.gap
  filter_upwards [H.size,H.hp] with i hi hh
  rw [hi.1,div_mul_eq_mul_div,← mul_assoc, mul_div_cancel_right₀ _ hh.ne',
    abs_of_pos (mul_pos hi.2.1 hi.2.1)]
  exact (mul_le_of_le_one_right hi.2.1.le hi.2.2).trans hi.2.2

end Ratio

variable (J : Sheet v S R)
include J

def ratioField (a : ι → E N) (h r t : ι → ℝ) (P : ι → Data N) (A : ι → Field N) :=
  sample a r (fun i => t i / h i) (fun i => A i - (P i).p)

lemma Sheet.scaled_bdd (H : Ratio l P a h r t) (hP : Picks l S P Λ) : Bdd l (ratioField a h r t P (seqR R P Λ h)) := by
  obtain ⟨_,_,C,hc,hC⟩ := J.weights
  intro L
  obtain ⟨K,hD,hg⟩ := H.gap_jets.bdd L
  refine ⟨C*(1+K),by positivity,?_⟩
  filter_upwards [H.inside L,H.size,H.hp,hg,H.parameter.eventually hC,hP] with i hi ht hh hb hw hp x hx
  let z := a i + r i • x
  have he := (hw _ hp.1 _ hp.2 z (subset_closure (hi x hx))).2
  have hd := hb x hx
  change |t i/h i * (P i).q z| ≤ K at hd
  rw [abs_mul,abs_div,abs_of_pos ht.2.1,abs_of_pos hh] at hd
  change |t i/h i * (R (P i) (Λ i) (h i) z - (P i).p z)| ≤ _
  have heq : t i/h i * (R (P i) (Λ i) (h i) z - (P i).p z) = t i * Z (P i) (R (P i) (Λ i)) (h i) z / 2 := by
    unfold Z; ring
  rw [heq,abs_div,abs_mul,abs_of_pos ht.2.1,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have ha : |Z (P i) (R (P i) (Λ i)) (h i) z| ≤ C * weight (P i) (h i) z :=
    he
  have hk : t i * weight (P i) (h i) z ≤ 1+K := by
    unfold weight
    rw [mul_add,mul_one,mul_div_left_comm,mul_comm |(P i).q z|]
    exact add_le_add ht.2.2 hd
  nlinarith [mul_le_mul_of_nonneg_left ha ht.2.1.le,mul_le_mul_of_nonneg_left hk hc.le]

lemma Sheet.residual_jets (H : Ratio l P a h r t) (hP : Picks l S P Λ) :
    BoundedJets l (sample a r (fun i => t i^3) (resR R P Λ h)) := by
  refine (J.res_small hP H.parameter 0 ?_).sample_jets H.toWindow
  filter_upwards [H.size] with i hi
  rw [abs_of_pos (pow_pos hi.2.1 3),Real.rpow_zero,inv_one]
  exact pow_le_one₀ hi.2.1.le hi.2.2

end Corner.Roam
