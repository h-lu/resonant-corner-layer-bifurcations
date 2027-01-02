module
public import Resonant.PulsePanel.Space

@[expose] public noncomputable section
namespace Corner.PulsePanel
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
open PulseCoeff Up ParamTrace
variable {O : Opens (ℝ × ℝ)} {E₀ : ℝ × ℝ → Field N} {Z₀ : ℝ × ℝ → X B}
  {l : ℕ} {j₀ : ControlLine} {σ : ι → ℝ} {π₀ : ι → ControlLine}
variable (q₀ : PulseCoeff.Selected B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
open PulseInput
variable {Z Z' f₀' g₀' : ι → X B} {γ₀ : ℝ} {flat : Bool}

open PulseTrack Corner.Germ
variable {δ₀ : ℝ} {ξ : ℝ × ℝ}

variable {X₀ : ι → ℝ}

open PulseWindow
variable {w₀ : (ℝ × ℝ) × ℝ}

open PulseBox
variable {s₁ : ℝ × ℝ} {u₀ : (ℝ × ℝ) × ℝ}


theorem extend {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {O : Opens M} {G : M → X B} {S : Set M}
    (hp : ∀ k, Panel O B k G) (hs : IsCompact S) (ho : S ⊆ O) :
    ∃ (L : Opens M) (F : M → Field N), S ⊆ L ∧ (L : Set M) ⊆ O ∧ Lift B L F G := by
  obtain ⟨K,hk,hs,h₀⟩ := exists_compact_between hs O.isOpen ho
  obtain ⟨F,hF⟩ := Up.panel_compact hp hk h₀
  exact ⟨⟨interior K,isOpen_interior⟩,F,hs,interior_subset.trans h₀,fun _ ht =>
    hF _ (interior_subset ht)⟩

def spine (h pwr : ℝ) := timeBox h pwr ×ˢ ({0} : Set ℝ)
def block (h pwr T : ℝ) := spine h pwr ×ˢ timeBox h (T+1)

structure Patch (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N)
    (A₀ : Past N) (J : ℕ → ℕ) (γ K T pwr : ℝ) (i : ℕ) (j : ControlLine) where
  small : p.H i ∈ Ioo (0:ℝ) 1
  band : PulseInput.Band B V (p.H i)
  P : Opens (ℝ × ℝ)
  Q : Opens ((ℝ × ℝ) × ℝ)
  φ : ℝ × ℝ → Field N
  ψ : (ℝ × ℝ) × ℝ → Field N
  left : spine (p.H i) pwr ⊆ P
  right : block (p.H i) pwr T ⊆ Q
  main : (P : Set (ℝ × ℝ)) ⊆ chartOpen B V W₀ p A₀ J γ K T i j
  full : (Q : Set ((ℝ × ℝ) × ℝ)) ⊆ graphOpen B V W₀ p A₀ J γ K T i j
  vec : Lift B P φ (PulseTrack.wave B V W₀ p J i j)
  whole : Lift B Q ψ (PulseBox.whole B V W₀ p A₀ J K i j)

lemma inside (hh : h ∈ Ioo (0:ℝ) 1) (ht : r ∈ timeBox h (T+1)) : |r| < h^T :=
  (abs_le.mpr ht).trans_lt (Real.rpow_lt_rpow_of_exponent_gt hh.1 hh.2 (lt_add_one _))

include q₀
theorem patch (hh : p.H i ∈ Ioo (0:ℝ) 1) (j : ControlLine)
    (hs : ∀ t ∈ timeBox (p.H i) pwr, Ready B V W₀ p A₀ J γ K T i j t) :
    Nonempty (Patch B V W₀ p A₀ J γ K T pwr i j) := by
  have h0 : (0:ℝ) ∈ timeBox (p.H i) pwr := abs_le.mp ((abs_zero.le).trans
    (Real.rpow_nonneg hh.1.le _))
  have hb := (hs _ h0).band
  have hS : IsCompact (spine (p.H i) pwr) := isCompact_Icc.prod isCompact_singleton
  have hl : spine (p.H i) pwr ⊆ chartOpen B V W₀ p A₀ J γ K T i j := by
    rintro ⟨t,a⟩ ⟨ht,ha⟩
    obtain rfl : a = 0 := ha
    exact (hs t ht).entry
  have hr : block (p.H i) pwr T ⊆ graphOpen B V W₀ p A₀ J γ K T i j :=
    fun _ h => ⟨hl h.1,inside hh h.2⟩
  obtain ⟨P,F,hp,hp',hf⟩ := extend (vec q₀ hb j K T) hS hl
  obtain ⟨Q,W,hq,hq',hw⟩ := extend (graph q₀ hb j K T) (hS.prod isCompact_Icc) hr
  exact ⟨hh,hb,P,Q,F,W,hp,hq,hp',hq',hf,hw⟩


end Corner.PulsePanel
