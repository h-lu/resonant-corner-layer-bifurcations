module
public import Resonant.FibreAction.Fixed
public import Resonant.Rotary.Positive
public import Resonant.FibreVolume.Mass

@[expose] public noncomputable section
namespace Corner.FibreAction
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m j : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k} {β : Weight B}

variable {d : Data (k+1)} {Y : Field (k+1+j)}

abbrev domain (ha : Geometry (rotated d j r)) : Base (k+1+j) := ⟨_,ha⟩

def rotations (ha : Geometry (rotated d j r)) : Symmetries (domain ha) where
  moves := {G | Rotary.Action (k := k) (j := j) G.g}
  mean_eq := by
    intro G hG
    ext x
    change d.p (quotient (k+1) j (G.g x)) = d.p (quotient (k+1) j x)
    rw [show quotient (k+1) j (G.g x) = quotient (k+1) j x from hG x]

lemma fixed_iff {ha : Geometry (rotated d j r)} {u : X (domain ha)}
    (hu : Reduce.Realizes (domain ha) Y u) :
    u ∈ (rotations ha).fixed ↔ Rotary.Fixed d j r Y := by
  constructor
  · intro hf x hx y hy he
    obtain ⟨g,hg,rfl⟩ := Rotary.transitive he
    let G : Motion (domain ha) := ⟨g,fun x => by
      change quotient (k+1) j (g x) ∈ d.Ω ↔ quotient (k+1) j x ∈ d.Ω
      rw [hg]⟩
    exact (hu ⟨x,hx⟩).trans ((DFunLike.congr_fun (hf G hg) ⟨x,hx⟩).symm.trans
      (hu (G.act ⟨x,hx⟩)).symm)
  intro hf G hG
  ext x
  rw [Motion.apply,← hu,← hu]
  exact hf _ (G.act x).2 _ x.2 (hG x)

lemma embed_fixed (p : Field (k+1)) (r : ℝ) (j : ℕ) :
    Rotary.Fixed d j r (FibreGauge.embed j p) := by
  intro x _ y _ he
  simp only [FibreGauge.embed,Function.comp_apply,he]

def liftWeight (hp : HalfSpace d) (ha : Geometry (rotated d j r))
    (b : Field (k+1)) (hb : Smooth d.closed b) (hb' : ∀ a ∈ d.closed, 0 < b a) :
    Weight (domain ha) where
  field := b ∘ quotient (k+1) j
  smooth := by
    intro x hx
    change x ∈ (rotated d j r).closed at hx
    rw [Rotation.closed hp] at hx
    exact (hb _ hx).comp _ (Rotation.smooth (hp _ hx))
  pos := fun x hx => hb' _ (show x ∈ quotient (k+1) j ⁻¹' d.closed by
    rw [← Rotation.closed hp j r]; exact hx)

lemma weight_fixed (hp : HalfSpace d) (ha : Geometry (rotated d j r))
    {b : Field (k+1)} (hb : Smooth d.closed b) (hb' : ∀ a ∈ d.closed, 0 < b a) :
    (liftWeight hp ha b hb hb').vec ∈ (rotations ha).fixed := by
  intro G hG
  ext x
  exact congrArg b (hG x)

end Corner.FibreAction
