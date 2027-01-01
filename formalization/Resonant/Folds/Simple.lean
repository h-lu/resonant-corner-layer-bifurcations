module
public import Resonant.Folds.Finiteness

@[expose] public noncomputable section
namespace Corner.Folds
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {N : ℕ}
variable {B : Base N} {x y : E N} {f g : Field N} {u v w : X B} {h a : ℝ}
variable {φ : Field N} {μ : ℝ} {z : X B}
variable {K U : Set (E N)}
variable {p p' : Y B} {r : X B} {b : ℝ}


lemma reg.no_orthogonal (hp : reg z (a,u,v)) (hw : L a u w = 0) (hr : L a u r = 0)
    (hw' : pair B w w = 1) (hr' : pair B r r = 1) : pair B w r ≠ 0 := by
  have hn : pair B v v = 1 := hp.1.norm
  have hnz (s : X B) (hs : L a u s = 0) (hs' : pair B s s = 1) : pair B v s ≠ 0 := by
    intro h
    have he := hp.proj hs
    rw [h,zero_smul] at he
    simp [he] at hs'
  rw [hp.proj hw,map_smul,smul_apply,smul_eq_mul]
  exact mul_ne_zero (hnz w hw hw') (hnz r hr hr')

lemma reg.physical_simple (hp : reg z (h^3,u,v)) (hh : 0 < h)
    (hf : ClassicalField B.d f) (hu : ∀ x : B.d.closed, f x = u x) (g : Field N) :
    Count (B.d.perturb g) h f {0} 1 := by
  obtain ⟨φ,hφ,_⟩ := zero_of_kernel hh hf hu (v := v) hp.1.ker hp.1.norm g
  refine ⟨⟨fun _ => 0,fun _ => φ,fun _ => ⟨rfl,hφ⟩,fun i j hij =>
    False.elim <| hij (Subsingleton.elim i j)⟩,?_⟩
  rintro k ⟨a,ψ,ha,ho⟩
  by_contra! hn
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,hn⟩
  have he (m : Fin k) : Mode (B.d.perturb g) h f 0 (ψ m) :=
    (show a m = 0 from (ha m).1) ▸ (ha m).2
  obtain ⟨w,hw,hw',hw''⟩ := kernel_of_zero hh hu (he i)
  obtain ⟨r,hr,hr',hr''⟩ := kernel_of_zero hh hu (he j)
  exact hp.no_orthogonal hw' hr' hw hr
    ((pair_rep hw'' hr'').trans (ho i j (by simp [i,j])))

lemma speed_physical (hp : root z (a,u,v))
    (hf : ClassicalField B.d f) (hu : ∀ x : B.d.closed, f x = u x)
    (hφ : ∀ x : B.d.closed, φ x = v x) :
    speed a u v = a * Pairing B.d φ (-Lap f) := by
  rw [speed,D_classical u hf hu,covector_S hp.ker]
  exact congrArg (a * ·) (pair_rep hφ (g := -Lap f) (fun _ => rfl))

lemma reg.physical_data (hp : reg z (h^3,u,v)) (hh : 0 < h)
    (hf : ClassicalField B.d f) (hu : ∀ x : B.d.closed, f x = u x) (g : Field N) :
    ∃ φ, Mode (B.d.perturb g) h f 0 φ ∧ cube (B.d.perturb g) φ ≠ 0 ∧
      Pairing (B.d.perturb g) φ (-Lap f) ≠ 0 ∧ ∀ x : B.d.closed, φ x = v x := by
  obtain ⟨φ,hφ,he⟩ := zero_of_kernel hh hf hu (v := v) hp.1.ker hp.1.norm g
  refine ⟨φ,hφ,?_,?_,he⟩
  · exact fun h => hp.cube_ne ((pair_cube he).trans h)
  · intro h
    apply hp.speed_ne
    rw [speed_physical hp.1 hf hu he]
    exact mul_eq_zero_of_right _ h


end Corner.Folds

