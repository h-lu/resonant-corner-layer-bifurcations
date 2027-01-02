module
public import Resonant.Pulse.Correct

@[expose] public noncomputable section
namespace Corner.Pulse
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {x y : E N} {D : Set (E N)} {p : Pulses N}
  {i j n k M : ℕ} {a b c h r s t C ε L A : ℝ} {H : ℕ → ℝ}
  {v : Normal} {U V : Family N} {f g u w χ η : Line} {q : Field N}
  {ι : Type} {l : Filter ι}


variable {z : Code} {x₀ : Controls} {d₀ J₂ ξ : ℝ} {Ξ : ℕ → Controls → ScalarChart N}

lemma targets_iff (h₁ : p.S i ≠ 0) (h₂ : p.nu i ≠ 0) (h₃ : (Ξ i x₀).M₃ d 0 ≠ 0) :
    targetMap p d Ξ a ε i z x₀ = 0 ↔ Targets p Ξ a ε z x₀ i := by
  simp only [targetMap,Targets,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero,
    div_eq_zero_iff,mul_eq_zero,h₁,h₂,h₃,or_false,sub_eq_zero]

lemma center_abs (z : Code) (i : ℕ) : |center z i| ≤ 1 :=
  abs_le.mpr (z i).1.2

lemma kind_abs (z : Code) (i : ℕ) : |kind z i| ≤ 1 :=
  abs_le.mpr (z i).2.2

lemma translate_bound (ha : 0 < a) (he : ε ∈ Ioo 0 (|J₂|/(4*a))) (i : ℕ) (z : Code) :
    |-(2*a^2*ε*center z i)| ≤ |-2*a*J₂|/2 := by
  rw [abs_neg,abs_mul,abs_of_pos (show 0 < 2*a^2*ε from by have := he.1; positivity),
    abs_mul,abs_mul,abs_neg,abs_of_pos (two_pos : (0:ℝ) < 2),abs_of_pos ha]
  apply (mul_le_of_le_one_right (by have := he.1; positivity) (center_abs z i)).trans
  have h := (lt_div_iff₀ (by positivity : (0:ℝ) < 4*a)).mp he.2
  have := he.1
  nlinarith [mul_lt_mul_of_pos_left h ha]

def Solvable (p : Pulses N) (d : Data N) (Ξ : ℕ → Controls → ScalarChart N)
    (a d₀ J₂ ε ξ : ℝ) (i : ℕ) :=
  p.S i ≠ 0 ∧ p.nu i ≠ 0 ∧ (∀ r, Box r → (Ξ i r).M₃ d 0 ≠ 0) ∧
    ContinuousOn (Function.uncurry (targetMap p d Ξ a ε i)) (univ ×ˢ cubeSet) ∧
    ∀ z, let F := targetMap p d Ξ a ε i z
      SquareBound (fun r => (F r).1 - d₀*(r i).1) ξ ∧
      SquareBound (fun r => (F r).2 + 2*a*J₂*(r i).2 + 2*a^2*ε*center z i) ξ

theorem interpolate (ha : 0 < a) (hd : 0 < d₀) (hj : J₂ ≠ 0)
    (he : ε ∈ Ioo 0 (|J₂|/(4*a))) (hξ : ξ ≤ d₀/2) (hξ' : ξ ≤ |-2*a*J₂|/2)
    (h : ∀ i, Solvable p d Ξ a d₀ J₂ ε ξ i) :
    Interpolate p Ξ a ε := by
  have hh := simultaneous (m := fun i z => -(2*a^2*ε*center z i))
    (F := targetMap p d Ξ a ε) hd.ne' (show -2*a*J₂ ≠ 0 by positivity)
    (by rwa [abs_of_pos hd]) hξ' (fun z i => translate_bound ha he i z)
    (fun i => (h i).2.2.2.1)
    (fun z i => by
      simpa only [neg_mul,sub_neg_eq_add] using (h i).2.2.2.2 z)
  obtain ⟨R,hR,hr⟩ := hh
  have hiff (z : Code) (r) (hb : Box r) (i) :=
    targets_iff (d := d) (p := p) (Ξ := Ξ) (a := a) (ε := ε) (z := z)
      (h i).1 (h i).2.1 ((h i).2.2.1 r hb)
  exact ⟨R,hR,fun z => ⟨(hr z).1,fun i => (hiff _ _ (hr z).1 i).mp ((hr z).2.1 i),
    fun s hs hw => (hr z).2.2 s hs (fun i => (hiff _ _ hs i).mpr (hw i))⟩⟩


lemma coeffs_pos (p : Pulses N) (hh : 0 < p.H i) : 0 < p.S i ∧ 0 < p.nu i := by
  unfold Pulses.nu Pulses.S
  constructor <;> positivity

lemma solvable_late (hH : Down p.H)
    (hm : ∀ᶠ i in atTop, ∀ r, Box r → 0 < (Ξ i r).M₃ d 0)
    (ht : TargetBounds p d Ξ a d₀ J₂ ε) (hξ : 0 < ξ) :
    ∀ᶠ i in atTop, Solvable p d Ξ a d₀ J₂ ε ξ i := by
  filter_upwards [hm,ht.2 ξ hξ] with i hi hs
  obtain ⟨h₁,h₂⟩ := coeffs_pos p (hH.1 i)
  exact ⟨h₁.ne',h₂.ne',fun _ h => (hi _ h).ne',ht.1 i,hs⟩

end Corner.Pulse
