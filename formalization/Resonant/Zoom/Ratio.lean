module
public import Resonant.Zoom.Flat

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped Classical ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e a : E N} {r s : ℝ} {f g u : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A P Q : ι → Field N}

open Outside
variable {U : Ultrafilter ι} {b a : ι → E N} {r h c : ι → ℝ}

variable {B θ : ℝ} {M : ℕ}

variable {v : Normal} {κ C ρ : ℝ} {W : Line} {D' : Set (E N)} {R : Family N}



variable {t : ι → ℝ}

/-- A physical length r = t h. The factor t may tend to zero in the outer part of the tube. -/
structure Ratio (l : Filter ι) (d : Data N) (a : ι → E N) (h r t : ι → ℝ) : Prop extends
    Window l d a r where
  parameter : Tendsto h l (𝓝[>] 0)
  size : ∀ᶠ i in l, r i = t i * h i ∧ t i ∈ Ioc 0 1
  gap : Limited l (fun i => t i / h i * d.q (a i))

def scaled (d : Data N) (a : ι → E N) (h r t : ι → ℝ) (A : ι → Field N) :=
  sample a r (fun i => t i / h i) (fun i => A i - d.p)

lemma View.ratio (V : View l d a h y) (hd : Geometry d) :
    Ratio l d a h h (fun _ => 1) :=
  { V.window hd with parameter := V.small
                     size := Eventually.of_forall fun i => by simp
                     gap := ⟨0,V.center.mono fun i hi => by simp [hi.2]⟩ }

namespace Ratio
variable (H : Ratio l d a h r t)
include H

lemma hp : ∀ᶠ i in l, 0 < h i := H.parameter.eventually eventually_mem_nhdsWithin

lemma small_t : Limited l t :=
  ⟨1,H.size.mono fun _ hi => (abs_of_pos hi.2.1).trans_le hi.2.2⟩

lemma gap_jets : BoundedJets l (sample a r (fun i => t i / h i) (fun _ => d.q)) := by
  refine H.toWindow.oscillation H.geom.gap_smooth ⟨1,?_⟩ H.gap
  filter_upwards [H.size,H.hp] with i hi hh
  rw [hi.1,div_mul_eq_mul_div,← mul_assoc, mul_div_cancel_right₀ _ hh.ne',
    abs_of_pos (mul_pos hi.2.1 hi.2.1)]
  exact (mul_le_of_le_one_right hi.2.1.le hi.2.2).trans hi.2.2

lemma scaled_bdd (hw : Weights d R) : Bdd l (scaled d a h r t (R ∘ h)) := by
  obtain ⟨_,_,C,hc,hC⟩ := hw
  intro L
  obtain ⟨D,hD,hg⟩ := H.gap_jets.bdd L
  refine ⟨C*(1+D),by positivity,?_⟩
  filter_upwards [H.inside L,H.size,H.hp,hg,H.parameter.eventually hC] with i hi ht hh hb hw x hx
  let z := a i + r i • x
  have he := (hw z (subset_closure (hi x hx))).2
  have hd := hb x hx
  change |t i/h i * d.q z| ≤ D at hd
  rw [abs_mul,abs_div,abs_of_pos ht.2.1,abs_of_pos hh] at hd
  change |t i/h i * (R (h i) z - d.p z)| ≤ _
  have heq : t i/h i * (R (h i) z - d.p z) = t i * Z d R (h i) z / 2 := by
    unfold Z; ring
  rw [heq,abs_div,abs_mul,abs_of_pos ht.2.1,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have ha : |Z d R (h i) z| ≤ C * weight d (h i) z :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans he
  have hk : t i * weight d (h i) z ≤ 1+D := by
    unfold weight
    rw [mul_add,mul_one,mul_div_left_comm,mul_comm |d.q z|]
    exact add_le_add ht.2.2 hd
  nlinarith [mul_le_mul_of_nonneg_left ha ht.2.1.le,mul_le_mul_of_nonneg_left hk hc.le]

lemma residual_jets (hr : ResidualFlat d R) :
    BoundedJets l (sample a r (fun i => t i^3) (residual d R ∘ h)) := by
  refine (residual_small hr H.parameter 0 ?_).sample_jets H.toWindow
  filter_upwards [H.size] with i hi
  rw [abs_of_pos (pow_pos hi.2.1 3),Real.rpow_zero,inv_one]
  exact pow_le_one₀ hi.2.1.le hi.2.2

end Ratio


end Corner.Zoom

