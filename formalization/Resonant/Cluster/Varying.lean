module
public import Resonant.Cluster.Dimension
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
variable {ι : Type} {R : Regime ι} {S : ι → Set ℝ} {mode : Bool}
    {K : ℕ} {dim : ι → Fin (K+1)} {d : Fin (K+1)} {H : ℕ → ℝ} {L L₀ P : ℝ}

lemma all_graphs {dim : ℕ → Fin (K+1)} {S : ℕ → Set ℝ}
    (hh : Down H) (E₀ : Setting β U c)
    (hs : ∀ d, Windows β U (fiber (RankOne.centers hh) dim d) S mode d) :
    ClusterGraphs B.d U β.field c H (fun i => dim i) S mode := by
  obtain ⟨L,hL,L₀,hL₀,P,hP,A,ha,hb,hf⟩ := choose_exponents E₀ hs
  refine ⟨L,hL,L₀,hL₀,P,hP,fun i => (A i).chart,fun i => (A i).graphC,ha,?_,?_⟩
  · intro n
    obtain ⟨a,h₁,h₂⟩ := ((eventually_gt_atTop (0:ℝ)).and (hb n)).exists
    exact ⟨a,h₁,h₂⟩
  · intro n M _
    refine ⟨1,one_pos,?_⟩
    filter_upwards [hf n M] with i hi t ht
    rw [_root_.one_mul]
    exact hi t ht

lemma both_graphs (dim : ℕ → Fin (K+1)) (hh : Down H) (E₀ : Setting β U c) :
    (Clusters B.d U β.field c H (fun i => dim i) L →
      ClusterGraphs B.d U β.field c H (fun i => dim i)
        (fun i => Icc (-((H i)^L)/2) ((H i)^L/2)) true) ∧
    (∀ S, FixedClusters B.d U β.field c H (fun i => dim i) L S →
      ClusterGraphs B.d U β.field c H (fun i => dim i) S false) := by
  constructor
  · intro hc
    apply all_graphs (dim := dim) hh E₀
    intro d
    exact E₀.moving_windows (R := fiber (RankOne.centers hh) dim d) (L := L)
      (restrict_fiber (dim := dim) (R := RankOne.centers hh)
        (F := fun i j => Central β U c (H i) (H i ^ L) j) hc d)
  · rintro S ⟨r,hr,hS⟩
    apply all_graphs (dim := dim) hh E₀
    intro d
    exact E₀.fixed_windows (R := fiber (RankOne.centers hh) dim d) (L := L) hr
      (restrict_fiber (dim := dim) (R := RankOne.centers hh)
        (F := fun i j => Static β U c (H i) (H i ^ L) r (S i) j) hS d)


end Corner.Cluster
