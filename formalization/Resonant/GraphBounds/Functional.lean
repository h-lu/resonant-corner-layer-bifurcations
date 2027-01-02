module
public import Resonant.GraphBounds.Confinement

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
variable {H₁ H₂ : ι → Wave → ℂ}


def DualBound (R : Regime ι) (S : Scale) (H₁ : ι → Wave → ℂ) :=
  ∃ K, Growth R K ∧ ∀ᶠ i in R.l, ∀ g, rapidWave g → period * ‖H₁ i g‖ ≤ K i * size S g

lemma DualBound.sub (h₁ : DualBound R S H₁) (h₂ : DualBound R S H₂) :
    DualBound R S (fun i g => H₁ i g - H₂ i g) := by
  obtain ⟨K,hk,ha⟩ := h₁
  obtain ⟨B,hb,hd⟩ := h₂
  refine ⟨_,hk.add hb R.scale,?_⟩
  filter_upwards [ha,hd] with i hi hv g hg
  refine (mul_le_mul_of_nonneg_left (norm_sub_le ..) Meridian.positive.le).trans ?_
  rw [mul_add,add_mul]
  exact add_le_add (hi g hg) (hv g hg)

lemma DualBound.congr (h₁ : DualBound R S H₁)
    (he : ∀ᶠ i in R.l, ∀ g, rapidWave g → H₂ i g = H₁ i g) : DualBound R S H₂ := by
  obtain ⟨K,hk,ha⟩ := h₁
  refine ⟨K,hk,?_⟩
  filter_upwards [ha,he] with i hi hv g hg
  rw [hv g hg]
  exact hi g hg

lemma DualBound.zero (R : Regime ι) (S : Scale) : DualBound R S (fun _ _ => 0) :=
  ⟨_,Variation.Growth.const (a := 0) le_rfl,Eventually.of_forall fun _ _ _ => by simp⟩

def Sized (R : Regime ι) (S : Scale) (Y : ι → Wave) :=
  Growth R (fun i => size S (Y i))

lemma Moderate.apply (hA : Moderate R S A) (hy : ∀ᶠ i in R.l, rapidWave (Y i))
    (hb : Sized R S Y) : DualBound R S (fun i g => A i g (Y i)) := by
  obtain ⟨K,hk,ha⟩ := hA
  refine ⟨_,hk.mul hb R.scale,?_⟩
  filter_upwards [ha,hy] with i hi hv g hg
  rw [mul_right_comm]
  exact hi g _ hg hv

def Below (R : Regime ι) (S : Scale) (Y : ι → Wave) (n : ℕ) :=
  ∀ s : List Letter, s.length < n → Sized R S (fun i => run s (Y i))

lemma Regular.transfer (hA : Regular R S A) (hy : ∀ᶠ i in R.l, rapidWave (Y i))
    (hb : Below R S Y n) (he : r.length + s.length < n) :
    DualBound R S (fun i g => A i (run r g) (run s (Y i))) := by
  induction r generalizing s A with
  | nil =>
    simp only [List.length_nil,zero_add] at he
    exact hA.base.apply (hy.mono fun _ hi => rapid s hi) (hb s he)
  | cons d r ih =>
    simp only [List.length_cons] at he
    refine ((ih (s := s) (hA.step d) (by omega)).sub
      (ih (s := d::s) hA (by simp only [List.length_cons]; omega))).congr ?_
    exact Eventually.of_forall fun i g _ => by simp [Words.comm,run]

structure Equation (R : Regime ι) (S : Scale) (A : ι → Words.Pairing) (Y : ι → Wave) :
    Prop where
  rapid : ∀ᶠ i in R.l, rapidWave (Y i)
  solves : ∀ᶠ i in R.l, ∀ g, rapidWave g → A i g (Y i) = 0
  regular : ∀ d, Regular R S (fun i => comm d (A i))

lemma Equation.defect (ha : Equation R S A Y) (hb : Below R S Y n)
    (he : r.length + s.length ≤ n) :
    DualBound R S (fun i g => A i (run r g) (run s (Y i))) := by
  induction s generalizing r with
  | nil =>
    exact (DualBound.zero R S).congr (ha.solves.mono fun i hi g hg => hi _ (Words.rapid r hg))
  | cons d s ih =>
    simp only [List.length_cons] at he
    refine (((ha.regular d).transfer (r := r) (s := s) ha.rapid hb (by omega)).sub
      (ih (r := d::r) (by simp only [List.length_cons]; omega))).congr ?_
    exact Eventually.of_forall fun i g _ => by simp [Words.comm,run]


end Corner.GraphBounds
