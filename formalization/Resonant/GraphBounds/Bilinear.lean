module
public import Resonant.GraphBounds.Pair
public import Resonant.Away.Estimates

@[expose] public noncomputable section
namespace Corner.GraphBounds
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : Line} {a b C h z x t k : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {p q : Plane} {I J : Axis}
open Words
variable {d e : Letter} {s r : List Letter} {P Q : Strip.Field}
variable {y y' : H} {c : ℝ} {T U : Words.Pairing}
open Away
variable {ι : Type} {R : Regime ι} {A D : ι → Words.Pairing}
  {B K : ι → ℝ} {Y W : ι → Wave} {χ : ι → ℂ} {E : ι → Strip.Field}


abbrev Growth (R : Regime ι) := Variation.Growth R.l R.h

lemma nn (hk : Growth R K) : ∀ᶠ i in R.l, 0 ≤ K i := by
  obtain ⟨_,_,_,ha⟩ := hk
  exact ha.mono fun _ h => h.1

def Moderate (R : Regime ι) (S : Scale) (A : ι → Words.Pairing) :=
  ∃ K, Growth R K ∧ ∀ᶠ i in R.l, ∀ g f, rapidWave g → rapidWave f →
    period * ‖A i g f‖ ≤ K i * size S g * size S f

def Same (R : Regime ι) (A D : ι → Words.Pairing) :=
  ∀ᶠ i in R.l, ∀ g f, rapidWave g → rapidWave f → A i g f = D i g f

lemma Moderate.congr (hA : Moderate R S A) (he : Same R D A) : Moderate R S D := by
  obtain ⟨K,hk,ha⟩ := hA
  refine ⟨K,hk,?_⟩
  filter_upwards [ha,he] with i hi hv g f hg hf
  rw [hv g f hg hf]
  exact hi g f hg hf

lemma Moderate.add (hA : Moderate R S A) (hD : Moderate R S D) :
    Moderate R S (fun i g f => A i g f + D i g f) := by
  obtain ⟨K,hk,ha⟩ := hA
  obtain ⟨B,hb,hd⟩ := hD
  refine ⟨_,hk.add hb R.scale,?_⟩
  filter_upwards [ha,hd] with i hi hv g f hg hf
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) Meridian.positive.le).trans ?_
  rw [mul_add,add_mul,add_mul]
  exact add_le_add (hi g f hg hf) (hv g f hg hf)

lemma Moderate.mul (hA : Moderate R S A) (hχ : Cost R false χ) :
    Moderate R S (fun i g f => χ i * A i g f) := by
  obtain ⟨K,hk,ha⟩ := hA
  have hc : Growth R (fun i => ‖χ i‖) := hχ
  refine ⟨_,hc.mul hk R.scale,?_⟩
  filter_upwards [ha] with i hi g f hg hf
  rw [norm_mul,mul_left_comm,mul_assoc ‖χ i‖,mul_assoc ‖χ i‖]
  exact mul_le_mul_of_nonneg_left (hi g f hg hf) (norm_nonneg _)

lemma Moderate.sub (hA : Moderate R S A) (hD : Moderate R S D) :
    Moderate R S (fun i g f => A i g f - D i g f) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hA.add (hD.mul (Cost.const R (-1:ℂ)))

def iterate : List Letter → Words.Pairing → Words.Pairing
  | [], T => T
  | d::s, T => iterate s (comm d T)

def Regular (R : Regime ι) (S : Scale) (A : ι → Words.Pairing) :=
  ∀ s, Moderate R S (fun i => iterate s (A i))

lemma Regular.base (hA : Regular R S A) : Moderate R S A := hA []

lemma Regular.step (hA : Regular R S A) (d : Letter) :
    Regular R S (fun i => comm d (A i)) := fun s => hA (d::s)

lemma Same.step (he : Same R A D) (d : Letter) :
    Same R (fun i => comm d (A i)) (fun i => comm d (D i)) := by
  filter_upwards [he] with i hi g f hg hf
  simp only [Words.comm,hi _ _ (gen_rapid d hg) hf,hi _ _ hg (gen_rapid d hf)]

lemma Same.iter (he : Same R A D) (s : List Letter) :
    Same R (fun i => iterate s (A i)) (fun i => iterate s (D i)) := by
  induction s generalizing A D with
  | nil => exact he
  | cons d s ih => exact ih (he.step d)

lemma Regular.congr (hA : Regular R S A) (he : Same R D A) : Regular R S D :=
  fun s => (hA s).congr (he.iter s)


end Corner.GraphBounds
