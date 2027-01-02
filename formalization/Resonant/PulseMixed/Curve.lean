module
public import Resonant.PulseMixed.Clock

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


def pair (p : Pulses N) (d : Data N) (D : Set (E N)) (V : Family N) (W₀ : Past N)
    (R₁ : Refs N) (i : ℕ) (x : E N) (j : ControlLine) (a : ℝ) (t : ℝ) :=
  let r := alongControl j a
  let h := timeH (p.H i) t
  V h x + (total p r x + W₀ i r h x) - R₁ (p.dataAt d r) D h x

include q₀
lemma pair_log (x : E N) (j : ControlLine) (ht : t ∈ span) (a : ℝ) (l : ℕ) :
    levels p B.d A₀ R₁ D l i (timeH (p.H i) t) (alongControl j a) x =
      iteratedDeriv l (pair p B.d D V W₀ R₁ i x j a) t := by
  let r := alongControl j a
  let g := fun h => V h x + (total p r x + W₀ i r h x) - R₁ (p.dataAt B.d r) D h x
  have he : (fun h => gap p B.d A₀ R₁ D i h r x) =ᶠ[𝓝 (timeH (p.H i) t)] g :=
    (q₀.past.identity i (forward q₀.built.1 i ht) r).mono fun h hh => by
      simp only [PulseMatch.gap,Pi.sub_apply,hh,Pi.add_apply,RefBuild.fixed,g]
  exact (RefBuild.log_congr he l).trans (LogBounds.rebase g _ t l).symm

lemma pair_reg (hx : x ∈ B.d.closed) (j : ControlLine)
    (ht : t ∈ span) (hv : RegularReferenceAt B.d V (timeH (p.H i) t))
    (he : PulseMatch.Regular p B.d R₁ D (timeH (p.H i) t)) :
    ContDiffAt ℝ ∞ (Function.uncurry (pair p B.d D V W₀ R₁ i x j)) (0,t) := by
  have hp : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => total p (alongControl j z.1) x) (0,t) := by
    simp only [alongControl,q₀.terms.affine j.1.2 j.2.2,Pi.add_apply,Pi.smul_apply]
    exact contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_const)
  have hs : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => timeH (p.H i) z.2) (0,t) :=
    ((time_smooth _).comp contDiff_snd).contDiffAt
  have hu := ((q₀.window i).joint _ (forward q₀.built.1 i ht) x hx j 0).comp (0,t)
    (contDiffAt_fst.prodMk (hs.prodMk contDiffAt_const))
  have h₀ := ((he j 0 ⟨by norm_num,one_pos⟩).2 x hx).comp (0,t)
    ((contDiffAt_fst.prodMk hs).prodMk contDiffAt_const)
  exact (((slice (hv.2 x hx)).comp (0,t) hs).add (hp.add hu)).sub h₀

include c₀ in
theorem traces : Tracks B.d p.H (levels p B.d A₀ R₁ D) := by
  have hh := q₀.built.1
  filter_upwards [grid_soon hh q₀.baseline.ref.1,grid_soon hh (regular c₀ q₀.terms q₀.label)]
    with i hi he x hx r u hr hu
  let j : ControlLine := (⟨r,hr⟩,⟨u,hu⟩)
  let M := pair p B.d D V W₀ R₁ i x j
  refine ⟨M 0,FirstTrace.speed M,fun t ht => ?_⟩
  have hs : ContDiffAt ℝ ∞ (Function.uncurry M) (0,t) :=
    pair_reg q₀ hx j ht (hi _ (forward hh i ht)) (he _ (forward hh i ht))
  refine ⟨FirstTrace.section_smooth hs,FirstTrace.speed_smooth (hs.of_le (by simp)),fun l => ?_⟩
  have hd := pair_log (i := i) (R₁ := R₁) q₀ x j ht
  refine ⟨?_,(commute hs l).congr_of_eventuallyEq (.of_forall fun a => hd a l)⟩
  simpa only [alongControl,move_zero] using hd 0 l


end Corner.PulseMixed
