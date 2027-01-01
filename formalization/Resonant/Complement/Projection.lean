module
public import Resonant.Complement.Trial

@[expose] public noncomputable section
namespace Corner.Complement
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce RankOne Directional Control
variable {N : ℕ} {d : Data N} {D K : Set (E N)} {v : Normal} {U V V₀ : Family N}
  {x y z : E N} {ψ f g φ : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {i k n j : ℕ} {m : ℤ}
  {W Y B₀ : Coeff N} {F G Z₀ : E N → Line} 
  {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ T₀ pwr : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {u : Field N} {r₀ r₁ : Controls}
  {B : Base N} {u₀ v₀ w₀ a₀ b₀ z₀ : X B} {Φ : RealChart N}
  {T : Outside.Collar B.d} {M : Annulus.Frame B.d D ρ}

def overlap (B : Base N) (T : Outside.Collar B.d) (Y : Coeff N) (n : ℕ) (p : Pulses N)
    (Ξ : ℕ → Controls → ScalarChart N) (i : ℕ) (r : Controls) :=
  pair B (vectorAt B Ξ i r) (trial B T Y n p i)

def weighted (B : Base N) (v u : X B) := pair B (v*v) u

lemma projected_mean (hv : Realizes B ψ v₀) (hu : Realizes B f u₀) :
    weighted B v₀ u₀ = PulsePrep.meanSq B.d f ψ := by
  have hs : Realizes B (ψ*ψ) (v₀*v₀) := fun x => by
    rw [Pi.mul_apply,hv x,ContinuousMap.mul_apply]
  rw [weighted,pair_rep (B := B) (f := ψ*ψ) hs hu,Compression.pair_symm,Pairing,PulsePrep.meanSq]
  simp only [sq,Pi.mul_apply]

lemma overlap_rate (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hu : Reference v B.d D U) (hL : 0 < p.L) (hγ : 0 < γ)
    (hf : Freeze v p B.d D U A₀ γ p₀ Ξ) (ch : Charts B p A₀ Ξ γ T₀ pwr)
    (s₀ : Slow.Patch B.d D T K)
    (hw : RefBuild.Tube v B.d D T W) (hp : RefBuild.Preliminary B.d T W V₀)
    (hy : Slow.SeriesBound T K Y) (n : ℕ) :
    Rate p.H (overlap B T Y n p Ξ) (↑(n+1) : ℝ) := by
  obtain ⟨C,hC,hb⟩ := Slow.trial_pair q hv hu hL hγ hf s₀ hw hp hy n
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,ch.slices q.built.1] with i hi hs
  rw [Real.rpow_natCast]
  refine (Bound.real.mpr hi).congr ?_
  intro r u hr hu
  filter_upwards [hs r u hr hu] with t ht
  exact pair_rep ht.vec_real (realized s₀ hy n p i)

lemma trial_mean (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hu : Reference v B.d D U) (hL : 0 < p.L) (hγ : 0 < γ)
    (hf : Freeze v p B.d D U A₀ γ p₀ Ξ) (ch : Charts B p A₀ Ξ γ T₀ pwr)
    (s₀ : Slow.Patch B.d D T K) (hne : D.Nonempty) (hy : Slow.SeriesBound T K Y)
    (he : ∀ y ∈ D, Y 0 y = NormalODE.push (Zoom.root B.d y) w)
    (hw : PulsePrep.Mean v w J₂) (n : ℕ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, SquareBound
      (fun r => weighted B (vectorAt B Ξ i r) (trial B T Y n p i) - J₂) ε := by
  filter_upwards [Slow.mean_limit q hv hu hL hγ hf s₀ hne hy he hw n hε,ch.slices q.built.1]
    with i hi hs
  refine PulsePrep.box_germ hi ?_
  intro r u hr hu
  filter_upwards [hs r u hr hu] with t ht
  exact congrArg (· - J₂) (projected_mean ht.vec_real (realized s₀ hy n p i))


end Corner.Complement
