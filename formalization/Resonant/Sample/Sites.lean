module
public import Resonant.Sample.Calculus

@[expose] public noncomputable section
namespace Corner.Sample
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside RefBuild Mobile Shore
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]


structure Site (N : ℕ) where
  d : Data N
  valid : Geometry d

def Site.tube (a : Site N) : Collar a.d := canonical a.valid

structure Path (N : ℕ) where
  base : Site N
  g : Field N
  smooth : Smooth base.d.closed g

def Path.run (c : Path N) (t : ℝ) : Site N :=
  ⟨vary c.base.d c.g t,Means.mean_geometry c.base.valid (p := c.base.d.p + t • c.g)
    (fun _ hx => (c.base.valid.mean_smooth _ hx).add
      (contDiffAt_const.smul (c.smooth _ hx)))⟩

lemma Path.origin (c : Path N) : c.run 0 = c.base := by
  have h : ∀ {a b : Site N}, a.d = b.d → a = b := by
    rintro ⟨_,_⟩ ⟨_,_⟩ h
    cases h
    rfl
  apply h
  change vary c.base.d c.g 0 = c.base.d
  rw [vary,zero_smul,add_zero]
  rfl

lemma Path.rebased (c : Path N) (t : ℝ) :
    (c.run t).tube = rebase c.base.tube (c.base.d.p + t • c.g) := rfl

abbrev Slow (N : ℕ) (X : Type) := Site N → E N → X
abbrev Profile (N : ℕ) := Slow N Line

def along (F : Slow N X) (c : Path N) (z : ℝ × E N) := F (c.run z.1) z.2

structure Pool (N : ℕ) where
  S : Set (Data N)
  Y : Directions N
  compact : SmoothCompactData S
  directions : UniformDirections S Y

/-- Include the stationary path even when the set of directions is empty. -/
structure Spot (P : Pool N) where
  c : Path N
  member : c.base.d ∈ P.S
  dir : c.g ∈ P.Y c.base.d ∨ c.g = 0
  t : ℝ
  unit : |t| ≤ 1
  x : E N
  closed : x ∈ c.base.d.closed

variable {P : Pool N}
def Spot.point (a : Spot P) := (a.t,a.x)
abbrev Spot.site (a : Spot P) := a.c.run a.t

def still (a : Site N) : Path N := ⟨a,0,fun _ _ => contDiffAt_const⟩

lemma still_run (a : Site N) (t : ℝ) : (still a).run t = a := by
  change (⟨a.d.mean (a.d.p+t • (0:Field N)),_⟩ : Site N) = a
  simp [Data.mean]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma along_still (F : Slow N X) (a : Site N) : along F (still a) = F a ∘ Prod.snd := by
  funext z
  rw [along,still_run]
  rfl

lemma point_bound (P : Pool N) : ∃ C > 0, ∀ a : Spot P, ‖a.point‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := Mobile.size P.compact
  refine ⟨max 1 C,by positivity,fun a => ?_⟩
  rw [Spot.point,Prod.norm_def,Real.norm_eq_abs]
  exact max_le_max a.unit (h _ a.member _ a.closed)

lemma spots (P : Pool N) :
    Tame (Spot.point (P := P)) (fun _ => id) := Tame.fixed contDiff_id (point_bound P)

lemma spots_space (P : Pool N) :
    Tame (Spot.point (P := P)) (fun _ => Prod.snd) :=
  Tame.fixed contDiff_snd (point_bound P)

lemma spots_time (P : Pool N) :
    Tame (Spot.point (P := P)) (fun _ => Prod.fst) :=
  Tame.fixed contDiff_fst (point_bound P)


end Corner.Sample
