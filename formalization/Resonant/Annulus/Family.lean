module
public import Resonant.Annulus.Construct
@[expose] public noncomputable section
namespace Corner.Annulus
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open MeasureTheory Physical Outside Locality
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k J : ℕ} {a b c ρ r s t h C L γ ε K P : ℝ} {T : Collar d}
  {H : ℕ → ℝ} {Y : Set (Field N)} {ι : Type}
open Away Reduce Folds Nonlinear RankOne
variable {R : Regime ι} {B : Base N} {Ψ : ι → Field N} {l : ι → ℝ}
variable {E₀ F₀ Ψ₀ : ℕ → Field N} {J₀ : ℕ} {I : ℕ → ℕ} {Q : Condition}

theorem exists_family (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hU : Reference v d D U) (hm : Isolated d U H L γ 2)
    (hy : Near d d.p Y) (hr : ρ ∈ Ioo 0 d.r₀) :
    ∃ p : Pulses N, ∃ s : ℕ → ℕ, StrictMono s ∧ p.H = H ∘ s ∧ p.L = L ∧
      PulseFamily d D U γ ρ Y p ∧ (∃ d₀ J₂, PulseTests v p.χ₁ p.χ₂ d₀ J₂) ∧
      ∃ n ε, Budget p n ε := by
  obtain ⟨_,_,hs⟩ := starting hm
  obtain ⟨χ₁,χ₂,d₀,J₂,ht⟩ := Pulse.tests hv
  obtain ⟨_,ha⟩ := construct hv hd hl hU hs hy hr ht
  obtain ⟨J,hJ⟩ := ha.exists
  obtain ⟨I,hi,_,_,hf,hb⟩ := hJ (fun _ _ _ => True)
    (fun _ _ => Eventually.of_forall fun _ => trivial)
  exact ⟨_,I,hi,rfl,rfl,hf,⟨d₀,J₂,ht⟩,hb⟩

end Corner.Annulus
