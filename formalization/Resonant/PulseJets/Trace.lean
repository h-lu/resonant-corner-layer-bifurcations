module
public import Resonant.PulseReal.Select
public import Resonant.RealBounds.Joint

@[expose] public noncomputable section
namespace Corner.PulseJets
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

open PulseReal FirstTrace
variable {ξ₀ : ι → E N}
  {L₀ : (x : ι) → PulseReal.Bundle B V W₀ p A₀ J γ K T pwr (I x) (π₀ x)}


lemma trace_path {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {y : ι → Y} {f : ι → Y → Field N} {g : ι → Y → X B} {L : ι → Opens Y}
    (hf : ∀ᶠ i in R.l, y i ∈ L i ∧ Lift B (L i) (f i) (g i))
    (hg : Fields R y false n n g) (hx : ∀ᶠ i in R.l, ξ₀ i ∈ B.d.closed) :
    Path R (fun i => (y i,ξ₀ i)) false n (fun i => Function.uncurry (f i)) := by
  apply hg.joint (S := fun i => (L i : Set Y)) le_rfl
  · exact (hf.and hx).mono fun i h => ⟨(L i).isOpen.uniqueDiffOn,h.1.1,h.2⟩
  filter_upwards [hf] with i hi t ht
  exact ⟨hi.2.smooth.contDiffAt ((L i).isOpen.mem_nhds ht),
    fun x hx => ⟨(hi.2 t ht).2 x hx,(hi.2 t ht).1 ⟨x,hx⟩⟩⟩

def coeffZ (B : Base N) (p : Pulses N) (A₀ : Past N) (i : ℕ) (j : ControlLine) (z : ℝ × ℝ) :=
  Corner.Z (p.dataAt B.d (alongControl j z.2))
    (Corner.adjusted p B.d A₀ i (alongControl j z.2)) (timeH (p.H i) z.1)

def coeffVec (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N) (i : ℕ)
    (j : ControlLine) (z : ℝ × ℝ) :=
  momentH (p.H i) z ^ 2 • physicalPot B V W₀ p i j z

include q₀ in
lemma lift_Z (hb : PulseInput.Band B V (p.H i)) (j : ControlLine) :
    Lift B (region (p.H i)) (coeffZ B p A₀ i j) (coeffVec B V W₀ p i j) := by
  have he : Lift B (region (p.H i)) (fun z => scalarPot B.d (PulseTrack.coeff V W₀ i j z)
      (momentH (p.H i) z)) (physicalPot B V W₀ p i j) := by
    intro z hz
    rw [pot_eq q₀ hb j hz]
    exact pot_lift q₀ hb j z hz
  apply (he.smul (a := fun z => momentH (p.H i) z ^ 2)
    (fun _ _ => ((time_reg _).pow 2).contDiffAt)).congr
  intro z hz
  funext x
  have ht := PulseInput.positive hb hz
  have hm := congrFun (translated q₀.past (alongControl j z.2) (Ioo_subset_Icc_self hz)) x
  simp only [Pi.sub_apply] at hm
  simp only [scalarPot,Pi.smul_apply,smul_eq_mul,mul_div_cancel₀ _ (pow_ne_zero 2 ht.ne')]
  simp only [coeffZ,Corner.Z,PulseTrack.coeff,momentH,hm]

def regionQ (P : PulsePanel.Patch B V W₀ p A₀ J γ K T pwr i j₀) :
    Opens ((ℝ × ℝ) × ℝ) :=
  ⟨{w | w ∈ P.Q ∧ w.1 ∈ P.P},P.Q.isOpen.inter (P.P.isOpen.preimage continuous_fst)⟩

def corr (P : PulsePanel.Patch B V W₀ p A₀ J γ K T pwr i j₀) (w : (ℝ × ℝ) × ℝ) :=
  P.ψ w - w.2 • P.φ w.1

lemma lift_corr (P : PulsePanel.Patch B V W₀ p A₀ J γ K T pwr i j₀) :
    Lift B (regionQ P) (corr P) (remainder B V W₀ p A₀ J K i j₀) := by
  intro w hw
  have hv := P.vec _ hw.2
  have hh := P.whole w hw.1
  refine ⟨hh.1.sub (hv.1.smul _),fun x hx => ?_⟩
  have hs := (hv.2 x hx).comp (f := fun z : ((ℝ × ℝ) × ℝ) × E N => (z.1.1,z.2))
    (w,x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (hh.2 x hx).sub (contDiffAt_fst.snd.smul hs)


end Corner.PulseJets
