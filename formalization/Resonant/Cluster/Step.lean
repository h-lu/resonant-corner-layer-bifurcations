module
public import Resonant.Cluster.ModelCost
public import Resonant.Cluster.PolynomialSize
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
variable {K : ι → Correction B k} {l : ι → Levels k}
def data (β : Weight B) (s : ℝ) (K : Correction B k) (T : Frame B k) (q : X B) :=
  args s (affine K q) (quadratic β K) (linear K T q)

def delta (β : Weight B) (s : ℝ) (K : Correction B k) (T : Frame B k) (q : X B) :=
  solution s (affine K q) (quadratic β K) (linear K T q)

variable {σ : ι → ℝ}

lemma data_limit (hk : Cost R false K) (hf : Cost R false F)
    (hs : Cost R false (fun i => (σ i)⁻¹)) (hq : Cost R true Q)
    (ht : Tendsto (fun i => σ i • quadratic β (K i)) R.l (𝓝 0)) :
    Tendsto (fun i => data β (σ i) (K i) (F i) (Q i)) R.l (𝓝 0) :=
  args_limit ht (apply_right (affine_cost hk) hq) (apply_right (linear_cost hk hf) hq) hs

lemma delta_flat (hk : Cost R false K) (hf : Cost R false F) (hr : Cost R false σ)
    (hs : Cost R false (fun i => (σ i)⁻¹)) (hq : Cost R true Q)
    (ht : Tendsto (fun i => σ i • quadratic β (K i)) R.l (𝓝 0)) :
    Cost R true (fun i => delta β (σ i) (K i) (F i) (Q i)) := by
  have he := branch_small ht (apply_right (affine_cost hk) hq)
    (apply_right (linear_cost hk hf) hq) hs
  exact he.smul hr

lemma delta_rotates (hs : ∀ᶠ i in R.l, σ i ≠ 0)
    (hc : ∀ i, K i = correct β (H i) (V i) (F i) (M i) (l i))
    (ht : Tendsto (fun i => data β (σ i) (K i) (F i) (Q i)) R.l (𝓝 0)) :
    ∀ᶠ i in R.l,
      let x := delta β (σ i) (K i) (F i) (Q i)
      Rotates β (H i) (V i) (F i) (M i) (l i) (Q i) x.1 x.2 := by
  filter_upwards [hs,ht.eventually branch_prop.solves] with i hi he
  have hm := solves (L := affine (K i) (Q i)) (b := linear (K i) (F i) (Q i))
    (Q := quadratic β (K i)) hi he
  dsimp only at hm
  rw [model_eq] at hm
  dsimp only [Rotates]
  rw [← hc i]
  exact hm


end Corner.Cluster
