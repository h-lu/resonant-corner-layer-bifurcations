module
public import Resonant.PulseMixed.Scale

@[expose] public noncomputable section
namespace Corner.PulseMixed
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s' h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}
open RingGap Annulus FiniteMean
variable {A₀ W₀ : Past N} {p : Pulses N} {r₀ r₁ : Controls}
  {P : Controls → Field N} {C : Controls → Family N} {Y₀ : Set (Field N)} {m : ℕ} {d₀ J₂ ρ : ℝ}
open Directional Corner.Complement
variable {Ξ : ℕ → Controls → ScalarChart N} {χ : RealChart N} {T pwr : ℝ}
  {μ : Line} {Z₁ X₁ : ℝ → X B} {G₁ : ℝ → Field N}
open PulseLine
variable {τ : ι → ℝ} {e z₀ : ι → X B} {f₀ : ι → RealPath N}
  {δ : ι → ℝ} {u₁ : ι → Controls}
open Mixed
variable {R₀ : Regime ι} {P₁ P₂ : ι → ℝ → X B} {Λ : ι → Line}
variable {hh : Down p.H}
open PulseCoeff Up
variable {O : Opens (ℝ × ℝ)} {E₀ : ℝ × ℝ → Field N} {Z₀ : ℝ × ℝ → X B}
  {l : ℕ} {j₀ : ControlLine} {σ : ι → ℝ} {π₀ : ι → ControlLine}
variable (q₀ : PulseCoeff.Selected B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
variable {R₁ : Refs N} {W₁ : Jets N} {χ₁ χ₂ : Line} {b₀ : ℝ} {S : Set (Data N)}
  {r₂ : Controls} {M : Coeff N} {h₀ : ℝ}

open Control
variable (c₀ : PulseMatch.Setting v B.d p R₁ W₁)

open PulseMatch
variable {G₀ G₁ : ℕ → ℝ → Controls → Field N} {m₀ : ℕ}


def Envelope (d : Data N) (H : ℕ → ℝ) (k : ℕ) (G : ℕ → ℝ → Controls → Field N) :=
  ∃ C > 0, ∃ b : ℝ, ∀ᶠ i in atTop, ∀ h ∈ grid H i, SquareJet d (G i h) k (C*h^b)

namespace Envelope

lemma const (hd : Geometry d) (hf : Smooth d.closed f) (H : ℕ → ℝ) (k : ℕ) :
    Envelope d H k (fun _ _ _ => f) := by
  obtain ⟨b,hb⟩ := uniform_jet hd hf k
  refine ⟨max 1 b,lt_max_of_lt_left one_pos,0,.of_forall fun i h _ => ?_⟩
  rw [Real.rpow_zero,mul_one]
  exact frozen hd hf (le_max_of_le_left zero_le_one) fun x hx =>
    (hb _ hx).trans (le_max_right ..)

lemma add (hd : Geometry d) (hh : Down H) (h₀ : Envelope d H k G₀) (h₁ : Envelope d H k G₁) :
    Envelope d H k (G₀ + G₁) := by
  obtain ⟨a,ha,x,hx⟩ := h₀
  obtain ⟨b,hb,y,hy⟩ := h₁
  refine ⟨a+b,by positivity,min x y,?_⟩
  filter_upwards [hx,hy,grid_soon hh (Ioo_mem_nhdsGT one_pos)] with i hi hj hs h ht
  have hp := grid_pos hh ht
  rw [add_mul]
  refine square_mono (square_add hd (hi h ht) (hj h ht)) (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hp (hs _ ht).2.le (min_le_left ..)) ha.le
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hp (hs _ ht).2.le (min_le_right ..)) hb.le

lemma scale (hd : Geometry d) (hh : Down H) (h₀ : Envelope d H k G₀)
    {f : Line} (ha : 0 < a) (he : ∀ᶠ h in 𝓝[>] (0:ℝ), |f h| ≤ a) :
    Envelope d H k (fun i h => f h • G₀ i h) := by
  obtain ⟨C,hC,b,hb⟩ := h₀
  refine ⟨a*C,by positivity,b,?_⟩
  filter_upwards [hb,grid_soon hh he] with i hi hj h ht
  rw [mul_assoc]
  exact square_mono (square_scale hd (hi _ ht) (f h))
    (mul_le_mul_of_nonneg_right (hj _ ht) (mul_nonneg hC.le (Real.rpow_nonneg (grid_pos hh ht).le _)))

lemma sub (hd : Geometry d) (hh : Down H) (h₀ : Envelope d H k G₀) (h₁ : Envelope d H k G₁) :
    Envelope d H k (G₀ - G₁) := by
  have he := h₁.scale hd hh (f := fun _ => -1) one_pos (.of_forall fun _ => by norm_num)
  simp only [neg_smul,one_smul] at he
  rw [sub_eq_add_neg]
  exact h₀.add hd hh he

lemma sum {ι : Type} (hd : Geometry d) (hh : Down H) (s : Finset ι)
    (G : ι → ℕ → ℝ → Controls → Field N) (hg : ∀ j, Envelope d H k (G j)) :
    Envelope d H k (∑ j ∈ s, G j) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact const hd (f := 0) (fun _ _ => contDiffAt_const) H k
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (hg j).add hd hh ih

lemma congr (h₀ : Envelope d H k G₀)
    (he : ∀ᶠ i in atTop, ∀ h ∈ grid H i, G₀ i h = G₁ i h) :
    Envelope d H k G₁ := by
  obtain ⟨a,ha,b,hb⟩ := h₀
  refine ⟨a,ha,b,?_⟩
  filter_upwards [hb,he] with i hi he h ht
  rw [← he _ ht]
  exact hi _ ht

end Envelope


end Corner.PulseMixed
