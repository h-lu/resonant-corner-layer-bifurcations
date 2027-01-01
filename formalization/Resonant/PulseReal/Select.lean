module
public import Resonant.PulseReal.Morse

@[expose] public noncomputable section
namespace Corner.PulseReal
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

open PulsePanel
variable {W₁ : ℝ × ℝ → Field N} {Φ₀ : Family N}

variable {D₀ : Values B} {Z₂ : ℝ → Values B} {G₂ : Sections N} {η₀ : Field N}


structure Bundle (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N)
    (A₀ : Past N) (J : ℕ → ℕ) (γ K T pwr : ℝ) (i : ℕ) (j : ControlLine) where
  patch : PulsePanel.Patch B V W₀ p A₀ J γ K T pwr i j
  ready : ∀ t ∈ timeBox (p.H i) pwr, Ready B V W₀ p A₀ J γ K T i j t
  inner : ∀ t ∈ timeBox (p.H i) pwr, (t,(0:ℝ)) ∈ chartOpen B V W₀ p A₀ J γ K (T+1) i j

def Supported (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N)
    (A₀ : Past N) (J : ℕ → ℕ) (γ K T pwr : ℝ) :=
  ∀ᶠ i in atTop, ∀ j, Nonempty (Bundle B V W₀ p A₀ J γ K T pwr i j)

lemma Bundle.near (b : Bundle B V W₀ p A₀ J γ K T pwr i j₀) :
    ∀ᶠ a in 𝓝 (0:ℝ), Around b.patch a ∧ ∀ t ∈ timeBox (p.H i) pwr,
      (t,a) ∈ chartOpen B V W₀ p A₀ J γ K (T+1) i j₀ :=
  b.patch.around.and (PulsePanel.tube (S := timeBox (p.H i) pwr) isCompact_Icc
    ((chartOpen B V W₀ p A₀ J γ K (T+1) i j₀).isOpen.preimage continuous_swap)
    (fun _ ht => b.inner _ ht))

include q₀
theorem supported (hv : Calibrated v) (hu : Reference v B.d D U) (hγ : 0 < γ) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ T : ℝ in atTop, ∀ᶠ pwr : ℝ in atTop,
      Supported B V W₀ p A₀ J γ K T pwr := by
  filter_upwards [PulseWindow.select q₀ hv hu hγ] with K hk
  have hp : Tendsto (fun t : ℝ => t+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [hk,hp.eventually hk] with T ho hi
  filter_upwards [ho,hi] with pwr ho hi
  filter_upwards [ho,hi,q₀.built.1.2.2.eventually (gt_mem_nhds zero_lt_one)] with i ho hi hh j
  obtain ⟨P⟩ := patch q₀ ⟨q₀.built.1.1 i,hh⟩ j (ho j)
  exact ⟨P,ho j,fun t ht => (hi j t ht).entry⟩

lemma continued (P₀ : PulsePanel.Patch B V W₀ p A₀ J γ K T pwr i j₀)
    (ha : Around P₀ c) (ht : t ∈ timeBox (p.H i) pwr) :
    let r := alongControl j₀ c
    let F := Corner.adjusted p B.d A₀ i r
    let χ := real B V W₀ p A₀ J K T pwr i r
    ContinueMode (p.dataAt B.d r) F (p.H i) t χ ∧
      |χ.b t| < p.H i ^ p.L / 8 ∧ p.H i ^ γ / 2 ≤ χ.M₃ (p.dataAt B.d r) t ∧
      ∀ l, Level (p.dataAt B.d r) (timeH (p.H i) t) (F (timeH (p.H i) t)) l →
        l ≠ χ.b t → 3*(p.H i)^p.L/4 ≤ |l| := by
  have hz := P₀.main (ha.1 t ht)
  have hf := (PulseWindow.valid hz).2.1
  have hb := Ioo_subset_Icc_self (PulseWindow.valid hz).1
  have hm := ha.selected t ht
  have hv := mode_real hf.margin.reg hf.unit hm.1 (fun _ hy => joint_slice (hm.2.1 _ hy))
  have he := (eigen_reg q₀ P₀.band hz).comp (f := fun x : ℝ => (x,c)) t
    (contDiffAt_id.prodMk contDiffAt_const)
  have hc := pair_cube hm.1
  refine ⟨⟨he,hm.2.1,(PulseLine.mode q₀.past _ hb).mpr hv,
    (PulseLine.count q₀.past _ hb).mpr hf.margin.count,hf.oriented.2.trans_eq hc⟩,
    hf.margin.center,hf.lower.le.trans_eq hc,?_⟩
  rintro l ⟨ψ,hψ⟩ hn
  exact hf.margin.gap _ ⟨ψ,(PulseLine.mode q₀.past _ hb).mp hψ⟩ hn



theorem rectangle (hr : ρ < B.d.r₀) (b : Bundle B V W₀ p A₀ J γ K T pwr i j₀) :
    ∀ᶠ c in 𝓝 (0:ℝ), RealRectangle B.d.Ω (p.H i) p.L γ (T+1) pwr
      (pulsePath p B.d A₀ (initial B V W₀ p A₀ J K T pwr) i j₀) c := by
  filter_upwards [b.near] with c hc
  refine ⟨rfl,mean_reg q₀ j₀ c,B.ok.gap_smooth,fun t ht => ?_⟩
  have hz := hc.1.1 t ht
  have hs := adjusted_reg q₀ hr j₀ c (Ioo_subset_Icc_self
    (PulseWindow.valid (b.patch.main hz)).1)
  have hm := (minimum_reg q₀ b.patch hz).comp (f := fun x : ℝ => (x,c)) t
    (contDiffAt_id.prodMk contDiffAt_const)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := continued q₀ b.patch hc.1 ht
  exact ⟨hs.1,hs.2,h₁,h₂,h₃,h₄,hm,(row q₀ b.patch hc.1 ht (hc.2 t ht)).minimum⟩


end Corner.PulseReal
