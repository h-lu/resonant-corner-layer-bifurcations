module
public import Resonant.ShapeSpeed.Energy
public import Resonant.Motion.Identity

@[expose] public noncomputable section
namespace Corner.ShapeSpeed
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}

def value (B : Block v P) (n m : ℕ) (τ : Bool) (q : Plane) :=
  B.levels q.1 q.2 n m τ

def cost (v : Normal) (S : Scale) (γ C D : ℝ) :=
  2 * speedError v S γ C + formError S γ C D

lemma selector {Q : Problem S} {F : ℝ → Op S} {g : Line}
    (he : F 0 = Q.T) (hf : ContDiffAt ℝ ∞ F 0) (hd : HasDerivAt g a 0)
    (hw : ∀ᶠ t in 𝓝 (0:ℝ), ∃ w, ‖w‖ = 1 ∧ Motion.Mode (F t) (g t) w) :
    ∃ u : graph S.A, u ≠ 0 ∧ equation (F 0) (g 0) u ∧
      HasDerivAt (fun t => energy (F t) u) (a * Rayleigh.mass u) 0 := by
  obtain ⟨T,ht⟩ := Motion.slopes hf
  obtain ⟨u,hn,hu,hv⟩ := Motion.slope_vector he hf.continuousAt ht hd hw
  rw [he]
  exact ⟨u,norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero),eigen hu,
    hv ▸ Motion.energy_deriv ht u⟩

theorem select (H : B.OpenAt q.1 q.2) (hs : S.L.potential = v.lower)
    (hd : HasDerivAt (value B n m τ ∘ path σ q) a 0) :
    ∃ u : graph S.A, u ≠ 0 ∧ equation (B.op S m q) (value B n m τ q) u ∧
      2 * angularEnergy (B.Y q.1) q.2 u + energy (variation B S σ q) u +
        2 * spin σ q.2 m * Rayleigh.mass u = a * Rayleigh.mass u := by
  let F := B.op S m ∘ path σ q
  let g := value B n m τ ∘ path σ q
  have hf : ContDiffAt ℝ ∞ F 0 :=
    (show ContDiffAt ℝ ∞ (B.op S m) (path σ q 0) by rw [basepoint]; exact H.smooth S m).comp
      0 (smooth_path σ q).contDiffAt
  have hb := H.self_of_nhds.toValid.bound S
  have he : F 0 = (hb.problem m).T := by simp only [F,Function.comp_apply,basepoint]; rfl
  have hw : ∀ᶠ t in 𝓝 (0:ℝ), ∃ w, ‖w‖ = 1 ∧ Motion.Mode (F t) (g t) w := by
    have hl : Tendsto (path σ q) (𝓝 0) (𝓝 q) := by
      simpa using (smooth_path σ q).continuous.tendsto 0
    filter_upwards [hl.eventually H] with t hr
    exact Motion.unit (OpTime.ordered hs hr.toValid
      ((B.exact_levels hr.toValid).ordered n m τ))
  obtain ⟨u,hn,hu,hd'⟩ := selector (Q := hb.problem m) (F := F) (g := g) he hf hd hw
  simp only [F,g,Function.comp_apply,basepoint] at hu
  exact ⟨u,hn,hu,(operator_deriv H u σ m).unique hd'⟩

lemma estimate (H : B.OpenAt q.1 q.2)
    (G : LevelAt v S (B.Y q.1) q.2 γ C (value B n m τ q) n m)
    (V : Compressed (B.Y q.1) q.2 (variation B S σ q) D)
    (hd : HasDerivAt (value B n m τ ∘ path σ q) a 0) :
    |a - 2*((meridianK (B.Y q.1) q.2 n)^2 + spin σ q.2 m)| ≤ cost v S γ C D * q.2^2 := by
  obtain ⟨u,hz,he,hu⟩ := select H G.ground.potential hd
  have h₁ : ModeAt v S (B.Y q.1) q.2 γ C (value B n m τ q) n m u := ⟨G,he⟩
  have hp := Rayleigh.mass_pos hz
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,abs_le,cost]
  constructor <;> linarith only [abs_le.mp h₁.kinetic_bound,abs_le.mp (h₁.small_form V),hu]

end Corner.ShapeSpeed
