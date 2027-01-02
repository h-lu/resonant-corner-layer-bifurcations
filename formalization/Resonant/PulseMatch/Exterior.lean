module
public import Resonant.PulseMatch.Low
public import Resonant.PulseFlow.Confinement

@[expose] public noncomputable section
namespace Corner.PulseMatch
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
variable (c₀ : Setting v B.d p R₁ W₁)


def grid (H : ℕ → ℝ) (i : ℕ) := Icc (H i/2) (2*H i)

lemma grid_pos (hh : Down H) (hb : h ∈ grid H i) : 0 < h := (half_pos (hh.1 i)).trans_le hb.1

lemma grid_soon {P : ℝ → Prop} (hh : Down H) (he : ∀ᶠ h in 𝓝[>] (0:ℝ), P h) :
    ∀ᶠ i in atTop, ∀ h ∈ grid H i, P h :=
  (tendsto_nhdsWithin_iff.mpr ⟨hh.2.2,.of_forall hh.1⟩).eventually (on_window he)

def currentZ (p : Pulses N) (d : Data N) (A₀ : Past N) (i : ℕ) (h : ℝ) (r : Controls) :=
  Z (p.dataAt d r) (Corner.adjusted p d A₀ i r) h

def secant (p : Pulses N) (d : Data N) (A₀ : Past N) (R₁ : Refs N) (D : Set (E N))
    (i : ℕ) (h : ℝ) (r : Controls) (x : E N) :=
  (currentZ p d A₀ i h r x + fullZ p d R₁ D h r x)/2

def gap (p : Pulses N) (d : Data N) (A₀ : Past N) (R₁ : Refs N) (D : Set (E N))
    (i : ℕ) (h : ℝ) (r : Controls) :=
  Corner.adjusted p d A₀ i r h - R₁ (p.dataAt d r) D h

lemma inner_strip (d : Data N) (D : Set (E N)) (c : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), strip d D (c*h) ⊆ coreTube d D h := by
  have ht := Zoom.short_scaled (tendsto_id : Tendsto id (𝓝[>] (0:ℝ)) (𝓝[>] 0))
    (tendsto_const_nhds (x := c))
  filter_upwards [ht] with h hh x hx
  obtain ⟨y,hy,t,ht,rfl⟩ := hx
  exact ⟨y,hy,t,abs_le.mp ((abs_le.mpr ht).trans
    ((le_abs_self (c*h)).trans (by rw [mul_comm]; exact hh))),rfl⟩

include q₀

lemma current (hb : h ∈ grid p.H i) (r : Controls) :
    currentZ p B.d A₀ i h r = Z B.d (base V W₀ i r) h := by
  have he := translated q₀.past r hb
  funext x
  exact congrArg (fun f : Field N => 2 * f x / h) he

lemma deviation (hb : h ∈ grid p.H i) (hr : Box r₀) :
    SupLE B.d (base V W₀ i r₀ h - V h) (4*h^2) := by
  rw [base,Pi.add_apply,add_sub_cancel_left]
  have he := (PulseLine.size q₀.past hb r₀ hr).2.1
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at he
  intro x hx
  refine (he _ hx).trans ?_
  have hle : p.H i ≤ 2*h := by linarith [hb.1]
  exact (pow_le_pow_left₀ (q₀.built.1.1 i).le hle 2).trans_eq (by ring)

include c₀

theorem positive (hv : Calibrated v) :
    ∃ a > 0, ∀ᶠ i in atTop, ∀ h ∈ grid p.H i, ∀ r, Box r → ∀ x ∈ B.d.closed,
      x ∉ coreTube B.d D h → a ≤ secant p B.d A₀ R₁ D i h r x := by
  obtain ⟨a,ha,c,_,hl⟩ := low_region B.ok hv q₀.label q₀.baseline.ref
  obtain ⟨b,hb,e,_,hle⟩ := low_box c₀ q₀.terms B.ok hv q₀.label q₀.baseline.ref
  have hh := q₀.built.1
  refine ⟨b/2,half_pos hb,?_⟩
  filter_upwards [grid_soon hh hl,grid_soon hh hle,grid_soon hh (inner_strip B.d D c),
    grid_soon hh (inner_strip B.d D e),grid_soon hh (Ioo_mem_nhdsGT (show 0 < a/16 by positivity))]
    with i h₁ h₂ h₃ h₄ h₅ h ht r hr x hx ho
  have hv : a/2 < currentZ p B.d A₀ i h r x := by
    rw [current q₀ ht]
    by_contra! hn
    exact ho (h₃ _ ht (PulseFlow.confined (grid_pos hh ht)
      (by linarith [(h₅ _ ht).2]) (deviation q₀ ht hr) (h₁ _ ht) hx (by linarith)))
  have hu : b < fullZ p B.d R₁ D h r x := lt_of_not_ge fun he =>
    ho (h₄ _ ht (h₂ _ ht r hr _ hx he))
  unfold secant
  linarith


end Corner.PulseMatch
