module
public import Resonant.Cluster.StepWindow
public import Resonant.Cluster.Patch
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
open Away Isolate
variable {ι : Type} {R : Regime ι} {H Λ δ : ι → ℝ}
    {V W Q : ι → X B} {F : ι → Frame B k} {M : ι → MatrixR k} {flat : Bool}
variable {l : ι → Levels k}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var shrink_fst inv_power)
open LogBounds (ref)
variable {L d : ℝ} {τ : ι → ℝ}
variable {K : ι → Correction B k} {σ : ι → ℝ}
variable {X₀ : ι → ℝ → Step B k}
def start (β : Weight B) (U : Family N) (R : Regime ι) (F : ι → Frame B k)
    (M : ι → MatrixR k) (l : ι → Levels k) :=
  fun i => correct β (R.h i) (base B U R i) (F i) (M i) (l i)

def correction (β : Weight B) (U : Family N) (R : Regime ι) (F : ι → Frame B k)
    (K : ι → Correction B k) (d : ℝ) :=
  fun i t => delta β (R.h i ^ d) (K i) (F i) (change β U (R.h i) t)

def Admissible (β : Weight B) (R : Regime ι) (K : ι → Correction B k) (d : ℝ) :=
  Tendsto (fun i => R.h i ^ d • quadratic β (K i)) R.l (𝓝 0)

lemma Seeds.admissible (C : Seeds β U R F M l L) :
    ∀ᶠ d in atTop, Admissible β R (start β U R F M l) d := by
  have hk : Cost R false (start β U R F M l) := C.centers.correct_cost
  have hq := quadratic_cost β hk
  have ht := eventually_scaled (W := Bil (Step B k)) hq
  exact ht

lemma Seeds.small (C : Seeds β U R F M l L) (E : Setting β U c)
    (hd : Admissible β R (start β U R F M l) d) :
    Cost (narrow R) true
      (fun i => correction β U R F (start β U R F M l) d i.1 i.2) := by
  have hk : Cost R false (start β U R F M l) := C.centers.correct_cost
  have hq := E.change_flat (narrow_var R)
  have ht := Tendsto.comp hd (shrink_fst R)
  exact delta_flat (narrowed hk) (narrowed C.centers.frame) (Cost.power (narrow R) d)
    (inv_power (narrow R) d) hq ht

lemma Seeds.rotation (C : Seeds β U R F M l L) (E : Setting β U c)
    (hd : Admissible β R (start β U R F M l) d) :
    ∀ᶠ i in (narrow R).l,
      let x := correction β U R F (start β U R F M l) d i.1 i.2
      Rotates β (R.h i.1) (base B U R i.1) (F i.1) (M i.1) (l i.1)
        (change β U (R.h i.1) i.2) x.1 x.2 := by
  have hk : Cost R false (start β U R F M l) := C.centers.correct_cost
  have ht := data_limit (narrowed hk) (narrowed C.centers.frame) (inv_power (narrow R) d)
    (E.change_flat (narrow_var R)) (Tendsto.comp hd (shrink_fst R))
  exact delta_rotates (H := (narrow R).h) (V := base B U (narrow R))
    (M := fun i => M i.1) (l := fun i => l i.1) ((narrow R).pos.mono fun _ hi =>
      (Real.rpow_pos_of_pos hi d).ne') (fun _ => rfl) ht


end Corner.Cluster
