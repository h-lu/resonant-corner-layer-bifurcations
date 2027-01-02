module
public import Resonant.ShapeMetric.Operations

@[expose] public noncomputable section
namespace Corner.ShapeMetric
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}
open ShapeODE
variable {E₀ E₁ E₂ : Plane → ℝ → Line} {A : ℝ → Line} {I : Set ℝ} {S : ℕ → Profile}
open ShapeTaylor

def width (P : Revolution) (p : Plane) (r : ℝ) := (base P p.1).b r p.2
def stretchX (P : Revolution) (p : Plane) (r : ℝ) := (base P p.1).c r p.2
def speedX (P : Revolution) (p : Plane) (r : ℝ) :=
  (base P p.1).a p.2 * (base P p.1).c r p.2 / (base P p.1).ρ
def volumeX (P : Revolution) (p : Plane) (r : ℝ) := radialVolume (base P p.1) p.2 r

lemma radial_width (hf : TorusFamily P) : Radial P.I (width P) := by
  have ha := radius_smooth hf
  have hn := pulled hf hf.2.2.2.2.1
  refine ⟨fun p hp => ?_,fun _ hr x => funext fun r => (frame hf hr).bp r x⟩
  have hs := ((ha _ hp.1).2 p.2).comp (f := Prod.fst) (p,(0:ℝ)) contDiffAt_fst
  have ht := ((hn _ hp.1).2 p.2).comp (f := Prod.fst) (p,(0:ℝ)) contDiffAt_fst
  exact hs.add (contDiffAt_snd.mul ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.contDiffAt.comp _ ht))

lemma radial_stretch (hf : TorusFamily P) : Radial P.I (stretchX P) := by
  have hg := derivative hf.1 (pulled hf hf.2.2.2.1)
  have hn := derivative hf.1 (pulled hf hf.2.2.2.2.1)
  refine ⟨fun p hp => ?_,fun _ hr x => funext fun r => (frame hf hr).cp r x⟩
  have hs := ((hg _ hp.1).2 p.2).comp (f := Prod.fst) (p,(0:ℝ)) contDiffAt_fst
  have ht := ((hn _ hp.1).2 p.2).comp (f := Prod.fst) (p,(0:ℝ)) contDiffAt_fst
  have hu : deriv (pull P P.γ p.1) p.2 ≠ 0 :=
    norm_pos_iff.mp ((frame hf hp.1).nz p.2)
  refine ((hs.add (contDiffAt_snd.smul ht)).norm ℝ ?_).div (hs.norm ℝ hu)
    (norm_ne_zero_iff.mpr hu)
  change deriv (pull P P.γ p.1) p.2 + (0:ℝ) • deriv (pull P P.normal p.1) p.2 ≠ 0
  rwa [zero_smul,add_zero]

lemma radial_speed (hf : TorusFamily P) : Radial P.I (speedX P) := by
  have hr : SmoothPeriodic P.I (fun ρ _ => ρ) :=
    fun _ _ => ⟨fun _ => rfl,fun _ => contDiffAt_fst⟩
  exact quotient (product (extend (radius_smooth hf)) (radial_stretch hf))
    (extend hr) (fun _ hp => (pos hf hp.1).ne')

lemma radial_volume (hf : TorusFamily P) : Radial P.I (volumeX P) :=
  product (radial_stretch hf) (radial_width hf)

lemma nonzero (hf : TorusFamily P) (hp : p ∈ Sector P.I) :
    0 < width P p 0 ∧ 0 < stretchX P p 0 ∧ 0 < speedX P p 0 := by
  have h := frame hf hp.1
  rw [width,stretchX,speedX,Strip.Frame.zero_b,h.zero_c,mul_one]
  exact ⟨h.pos _,one_pos,div_pos (h.pos _) h.rho⟩

end Corner.ShapeMetric
