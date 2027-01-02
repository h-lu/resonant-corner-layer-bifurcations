module
public import Resonant.Confinement.Orders

@[expose] public noncomputable section
namespace Corner.Confinement
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Quartic Doublet
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P : Problem S} {R : Resolution P}
  {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling} {p : PhaseFamily}
  {k i j n m : ℕ} {a b c h s t C K r ε : ℝ} {σ τ : Bool}
  {u w f g e d ξ ζ : Wave} {α β γ μ : ℂ} {Y Z : H}
  {d₁ : Data 2} {D : Set (E 2)}
open Compass
variable {δ ρ : ℝ}
open Corner.Orientation Passage
variable {η κ : ℝ} {G : Strip.Axis → Wave}


def Quality (v : Normal) (M : Cylinder) (S : Scale) (j : ℕ) (h : ℝ) (n : ℕ) (f : Wave)
    (A : ℝ) :=
  Test (reference v M h n) f (h^j) ∧
    ∃ a G, |a-waveCompare v M h n 0| ≤ A*h^2 ∧ Flux.Trial v M S h 1 a (A*h^(j+2)) f G

def Sequence (v : Normal) (M : Cylinder) (S : Scale) (L : Levels) (c : ℝ)
    (F : ℕ → ℝ → ℕ → Wave) :=
  ∀ j : ℕ, 0 < j → ∃ A > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n, NearEnergy v M L c h n 0 →
    Quality v M S j h n (F j h n) A

variable {F : ℕ → ℝ → ℕ → Wave}

lemma Sequence.both (Q : Sequence v M S L c F) (hv : Calibrated v) (hm : ModelSmooth M)
    (H : Ready v M S L ψ c C) (j : ℕ) (hj : 0 < j) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n, NearEnergy v M L c h n 0 →
      |L h n 0 true - L h n 0 false| ≤ 2*h^j ∧ waveNorm (F j h n - ψ h n 0) ≤ 127*h^j := by
  obtain ⟨A,_,hA⟩ := Q j hj
  filter_upwards [H.bands,hA,narrow hv hm S c A hj] with h h₁ h₂ h₃
  intro n hn
  obtain ⟨hf,a,G,ha,hT⟩ := h₂ n hn
  obtain ⟨hu,ho⟩ := h₁.2 n hn
  exact estimate hv hm h₁.1 hn hu ho hf (ha.trans h₃.2.1) hT
    (pow_pos h₁.1.valid.hp j) h₃.1 h₃.2.2

theorem Sequence.splitting (Q : Sequence v M S L c F) (hv : Calibrated v) (hm : ModelSmooth M)
    (ht : M.toroidal = false) (H : Ready v M S L ψ c C) : Compass.Splitting v M L c := by
  intro K hK
  obtain ⟨j,hj⟩ := exists_nat_gt K
  have hp : 0 < j := by exact_mod_cast hK.trans hj
  refine ⟨2,two_pos,?_⟩
  filter_upwards [H.bands,Q.both hv hm H j hp] with h h₁ h₂
  intro n m hn _
  have hx := hn.1.resolve_left (by simp [ht])
  subst m
  have he := Real.rpow_le_rpow_of_exponent_ge h₁.1.valid.hp h₁.1.size hj.le
  rw [Real.rpow_natCast] at he
  exact (h₂ n hn).1.trans (mul_le_mul_of_nonneg_left he zero_le_two)


end Corner.Confinement
