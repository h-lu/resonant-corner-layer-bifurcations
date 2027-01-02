module
public import Resonant.NormalGraph.Solve

@[expose] public noncomputable section
namespace Corner.PhaseSection
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open NearZero
variable {θ α : E m} {v y₀ : E n} {Y : E m → E n → E n}
    {P : E m → E n → E k} {γ : E m → E n} {L : E n →L[ℝ] E n}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalGraph
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : E m × E n → ℝ} {U : E m × E n → E k} {W : E k → E k}

lemma zero_iff : gradient Φ x = 0 ↔ fderiv ℝ Φ x = 0 := by
  constructor
  · intro h
    ext y
    rw [← inner_gradient_left,h]
    simp
  · intro h
    simp [gradient,h]

lemma second {φ : Z → ℝ} {u : X → Z} {p : X}
    (hf : ContDiffAt ℝ ∞ φ (u p)) (hu : ContDiffAt ℝ ∞ u p)
    (hz : fderiv ℝ φ (u p) = 0) (y z : X) :
    fderiv ℝ (fderiv ℝ (φ ∘ u)) p y z =
    fderiv ℝ (fderiv ℝ φ) (u p) (fderiv ℝ u p y) (fderiv ℝ u p z) := by
  have h₁ : ContDiffAt ℝ 2 φ (u p) := hf.of_le (by simp)
  have h₂ : ContDiffAt ℝ 2 u p := hu.of_le (by simp)
  have he : fderiv ℝ (φ ∘ u) =ᶠ[𝓝 p]
      fun t => (fderiv ℝ φ (u t)).comp (fderiv ℝ u t) := by
    filter_upwards [hu.continuousAt.eventually (h₁.eventually (by simp)),
      h₂.eventually (by simp)] with t h g
    exact fderiv_comp t (h.differentiableAt (by decide)) (g.differentiableAt (by decide))
  have df := ((h₁.fderiv_right (by decide : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt
    (by decide)).hasFDerivAt
  have du := ((h₂.fderiv_right (by decide : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt
    (by decide)).hasFDerivAt
  have de := (df.comp p (hu.differentiableAt (by simp)).hasFDerivAt).clm_comp du
  rw [he.fderiv_eq]
  erw [de.fderiv]
  change fderiv ℝ φ (u p) _ + _ = _
  rw [hz,_root_.zero_apply,zero_add]
  rfl

def fixed (f : E m × E n → ℝ) := ∀ t, gradient (fun u => f (t,u)) 0 = 0

lemma stationary (hs : fixed f) (hf : ContDiffAt ℝ ∞ f (θ,0)) :
    gradient (fun t => f (t,0)) θ = 0 ↔ fderiv ℝ f (θ,0) = 0 := by
  rw [zero_iff]
  have hd := hf.differentiableAt (by simp)
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    rintro ⟨u,v⟩
    rw [show (u,v) = (u,(0:E n)) + ((0:E m),v) by simp,map_add,← horizontal hd,
      ← vertical hd,h,zero_iff.mp (hs θ)]
    simp
  · intro h
    ext u
    rw [horizontal hd,h]
    rfl

set_option synthInstance.maxHeartbeats 65000 in
lemma cross (hs : fixed f) (hf : ContDiffAt ℝ ∞ f (θ,0)) (u : E m) (v : E n) :
    fderiv ℝ (fderiv ℝ f) (θ,0) (u,0) (0,v) = 0 := by
  have h₁ : ContDiffAt ℝ 2 f (θ,0) := hf.of_le (by simp)
  have hd := ((h₁.fderiv_right (by decide : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt
    (by decide)).hasFDerivAt
  have h := hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) ((0:E m),v) (θ,(0:E n)))
  have ht : ContinuousAt (fun t : E m => (t,(0:E n))) θ :=
    continuousAt_id.prodMk continuousAt_const
  have he : (fun t : E m => fderiv ℝ f (t,0) (0,v)) =ᶠ[𝓝 θ] fun _ => (0:ℝ) := by
    filter_upwards [ht.eventually (h₁.eventually (by simp))] with t h
    rw [← vertical (h.differentiableAt (by decide)),zero_iff.mp (hs t)]
    rfl
  have he' := horizontal h.differentiableAt u
  erw [he.fderiv_eq,(hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) θ).fderiv,h.fderiv] at he'
  change 0 = _ + fderiv ℝ (fderiv ℝ f) (θ,0) (u,0) (0,v) at he'
  simpa using he'.symm

end Corner.PhaseSection
