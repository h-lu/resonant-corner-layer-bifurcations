module
public import Resonant.PulseArc.Shape

@[expose] public noncomputable section
namespace Corner.PulseArc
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
open Isolate Corner.Complement
variable {Z₁ V₁ : ℝ → X B} {μ : Line} {f₀ g₀ : X B}
variable {κ β θ q P Q : ℝ} {hh : Down p.H}
open Corner.Separation
open Pulse
variable {r₂ r₃ : Controls} {Ξ' : ℕ → Controls → ScalarChart N}
open Turning
variable {g₁ y₁ c₁ f₁ h₁ : ℕ → Controls → Line} {η ξ δ : ℝ}
variable {m₁ : ℕ} {b₁ : ℝ} {σ : ScalarChart N}

structure PhysicalWindow (d : Data N) (D : Set (E N)) (U : Family N)
    (A : ℝ) (M : ℕ) (h L q : ℝ) (σ : ScalarChart N) (j : ℕ) : Prop where
  count : Count d h (U h) (Iio (-(h^L/2))) j
  embeds : Embeds d (rootSet σ.m (h^q)) σ.u
  exact : Turning.Slices d D A M 0 h q σ
  signs : ∀ t : ℝ, |t| ≤ h^q → ∀ y, y^2 = -σ.m t →
    SignedInertia d (timeH h t) (σ.u t y) j y
  fold : ∀ t : ℝ, |t| ≤ h^q → σ.m t = 0 → deriv σ.m t ≠ 0 →
    Fold d (timeH h t) (σ.u t 0)

lemma PhysicalWindow.branches (hp : PhysicalWindow d D U b₁ m₁ h L q σ j) (hd : Geometry d)
    (hs : Shape σ.m (h^q) (deriv σ.b 0) ε) :
    Branches d D b₁ m₁ 0 h (h^q) j σ.m σ.u := by
  obtain ⟨b,hb⟩ := hs.peak
  refine ⟨hp.embeds,fun t ht => ⟨hs.smooth _ ht,hs.negative ht,hp.exact t ht,hp.signs _ ht⟩,
    hs.left,hs.right,b,hb.inside,hb.strict,fun hn _ ht => (hb.maximal ht).trans_lt hn,
    fun hz => one_crossing (B := ⟨d,hd⟩) hs.toArc hb hz hp.embeds,?_⟩
  intro hf
  obtain ⟨l,u,hg,_⟩ := hs.gap hb hf
  have ⟨hl,hl',hu,h₁,h₂,h₃,h₄,_⟩ := hg
  exact ⟨l,u,hg,hp.fold _ (abs_lt.mpr ⟨hl,hl'.trans hu⟩).le h₁ h₃.ne',
    hp.fold _ (abs_lt.mpr ⟨hl.trans hl',hu⟩).le h₂ h₄.ne⟩

lemma scalar (hd : Geometry d) (hh : 0 < h) (hp : PhysicalWindow d D U b₁ m₁ h L q σ j)
    (hg : h^γ ≤ σ.M₃ d 0) (hb : |σ.b 0| < h^L/2)
    (hj : ∀ c, Level d h (U h) c → c ≠ σ.b 0 → h^L ≤ |c|)
    (hs : Shape σ.m (h^q) (deriv σ.b 0) ε)
    (hn : Shape σ.normalized (h^q) (deriv σ.b 0) ε)
    (he : ε ≤ η) (hw : 4*ε ≤ η*(deriv σ.b 0)^2)
    (hr : ∀ t : ℝ, |t| ≤ h^q → RootEstimates d h t L ε σ)
    (ht : ∀ t ∈ timeBox h q, ContinueMode d U h t σ.toRealChart ∧
      Minimum d U h t (h^θ) σ.toRealChart ∧
      ContDiffAt ℝ ∞ σ.s t ∧ 0 < σ.s t ∧ |σ.s t - 1| ≤ η) :
    ScalarWindow d D U b₁ m₁ 0 h L γ θ q η σ := by
  refine ⟨⟨j,hp.count,hp.branches hd hs⟩,hs.speed,hg,hb,hj,
    Turning.centers hs hn hw hr,fun t h => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := ht t (abs_le.mp h)
  exact ⟨h₁,h₂,increase hh ((Real.rpow_pos_of_pos hh _).trans_le hg) (hr _ h) he,
    (hs.curve _ h).trans he,h₃,h₄,h₅,(hn.curve _ h).trans he⟩


end Corner.PulseArc
