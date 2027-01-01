module
public import Resonant.ShapePeel.Entries
public import Resonant.ShapePencil.Correction

@[expose] public noncomputable section
namespace Corner.ShapePeel
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip ShapeOrder ShapeTaylor
open ShapeODE (Profile Sector Growing)
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {U V W : Profile} {f g : Line} {κ : Bool} {m₀ : ℤ}
open ShapeSlide
open ShapePotential (read)
variable {R T : ShapeOrder.Family} {A E : ℕ → Profile}
open ShapeKinetic

def tilt (P : Revolution) (ρ x : ℝ) := -(ρ^2 * twist P (ρ,x) 0)

lemma tilt_reg (hf : TorusFamily P) (hi : I ⊆ P.I) : SmoothPeriodic I (tilt P) := by
  intro ρ hr
  have h := (twist_reg hf).cut 0 ρ (hi hr)
  refine ⟨fun x => ?_,fun x => ?_⟩
  · unfold tilt
    rw [(twist_reg hf).periodic ρ (hi hr)]
  exact ((contDiffAt_fst.pow 2).mul (h.2 x)).neg

lemma potentialD_odd (hp : p ∈ Sector (interior B.K)) :
    Function.Odd (potentialD B p) := by
  intro z
  rw [potentialD,potentialD,coef_even B p,coef_odd hp]
  ring

lemma diag (hp : p ∈ Sector (interior B.K)) (i : Axis) : Function.Odd (first B i i p) := by
  intro z
  fin_cases i <;>
    simp [first,vary,Strip.normal,Strip.tangent,val,normalD,tangentD,outer]
  exact potentialD_odd hp z

lemma cross (B : Block v P) (p : Plane) : Function.Even (first B 0 1 p) := by
  intro z
  simp [first,vary,Strip.normal,Strip.tangent,val,normalD,tangentD,outer]

lemma mixed (B : Block v P) (p : Plane) (z : ℝ) :
    first B 1 2 p z = z * tilt P p.1 p.2 := by
  simp [first,vary,Strip.normal,Strip.tangent,val,normalD,tangentD,outer,tilt]
  ring

variable {Z : ShapePencil.Entries}

structure Expansion (B : Block v P) (Z : ShapePencil.Entries) : Prop
    extends ShapePencil.Head (interior B.K) Z (tilt P) where
  rem : ∀ ⦃K⦄, K ⊆ interior B.K → IsCompact K → ∀ i j n,
    Size K (n+1) (change B i j - step * sample (Z i j) n)

theorem expand (B : Block v P) : ∃ Z, Expansion B Z := by
  choose A ha hz he using show ∀ i j, ∃ A, Source (interior B.K) (change B i j) A ∧
      EqOn (A 0) 0 (Sector (interior B.K)) ∧
      EqOn (A 1) (first B i j) (Sector (interior B.K)) from change_start B
  let Z : ShapePencil.Entries := fun i j n => A i j (n+1)
  have hh (p) (hp : p ∈ Sector (interior B.K)) (i j : Axis) : Z i j 0 p = first B i j p :=
    he i j hp
  have hi := interior_subset.trans B.inside
  refine ⟨Z,⟨⟨isOpen_interior,fun _ h => ShapeAngle.pos B.family (hi h),
    fun i j n => (ha i j).reg _⟩,?_,?_,?_,?_,tilt_reg B.family hi⟩,?_⟩
  · intro p hp i
    rw [hh p hp]
    exact diag hp i
  · intro p hp
    rw [hh p hp]
    exact cross B p
  · intro p hp i j
    rw [hh p hp,hh p hp,first_swap]
  · intro p hp z
    rw [hh p hp,mixed]
  intro K hk hc i j n
  have ht := (ha i j).rem ⟨isOpen_interior,hc,hk⟩ (n+1)
  rw [sample_tail] at ht
  apply ht.congr
  filter_upwards [inside K] with y hy
  have hu : read (A i j 0) y.1 y.2 = 0 :=
    congrFun (hz i j (show (y.1.1,y.2.2) ∈ Sector (interior B.K) from ⟨hk hy.1,trivial⟩)) _
  rw [Pi.sub_apply,Pi.sub_apply,Pi.add_apply,Pi.add_apply,hu,zero_add]
  rfl

theorem series (B : Block v P) :
    ∃ Z A e, Expansion B Z ∧ ShapeFlow.Series v (interior B.K) (ShapePencil.powers Z) A e := by
  obtain ⟨Z,hz⟩ := expand B
  obtain ⟨A,e,h⟩ := hz.toHead.series B.cal
  exact ⟨Z,A,e,hz,h⟩

end Corner.ShapePeel
