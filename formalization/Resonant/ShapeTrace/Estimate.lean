module
public import Resonant.ShapeTrace.Curve
public import Resonant.NormalODE.Tensor

@[expose] public noncomputable section
namespace Corner.ShapeTrace
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside
variable {N j k i l : ℕ} {d : Data N} {v : Normal} {D : Set (E N)}
    {f g : Field N} {x y e : E N} {U V : Family N} {A : Coeff N} {γ : ℝ → E N}
    {a b s t h r C : ℝ}

def theta (d : Data N) (U : Family N) (A : Coeff N) (j : ℕ) (s h : ℝ) (y : E N) :=
  jetError d U A j h y s

def vanishes (j : ℕ) (u : Line) := Tendsto (fun h => u h / h^j) (𝓝[>] (0:ℝ)) (𝓝 0)

lemma value (hA : Expansion v d D U A) (hy : y ∈ d.surface) (j k l : ℕ)
    (s : ℝ) (I : Fin l → Fin N) :
    vanishes j (fun h => cov d (fun z => iteratedDeriv k (jetError d U A j h z) s) l y
      (fun i => NormalODE.axis (I i))) := by
  obtain ⟨C,hC,hb⟩ := hA.2.2.2 j 0 l k
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have he := (ht.const_mul C).mul_const (Real.sqrt (1+s^2)^(j+2))
  rw [mul_zero,zero_mul] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [self_mem_nhdsWithin,hb,Zoom.short_scaled
    (show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝[>] 0) from tendsto_id)
    (tendsto_const_nhds (x := s))] with h hp hh hs
  change 0 < h at hp
  have h₁ := hh y hy s hs
  simp only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one] at h₁
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hp j),div_le_iff₀ (pow_pos hp j)]
  exact ((Zoom.cov_le d _ l y I).trans h₁).trans_eq (by ring)

lemma normal (hA : Expansion v d D U A) (hy : y ∈ d.surface) (j k : ℕ) (s : ℝ) :
    vanishes j (fun h => iteratedDeriv k (jetError d U A j h y) s) :=
  value hA hy j k 0 s (fun i => Fin.elim0 i)

lemma smooth (hd : Geometry d) (hu : Reference v d D U) (hA : Expansion v d D U A)
    (j : ℕ) (s : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Smooth d.surface (theta d U A j s h) := by
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have he := (ht.mul_const s).abs
  rw [zero_mul,abs_zero] at he
  filter_upwards [Zoom.smoothN hu.1,he.eventually (gt_mem_nhds hd.2.2.2.2.2.2.2.2.1)] with h hh hs y hy
  have hx := (Zoom.in_tube hd hy hs)
  have hr := (Zoom.at_reg hd hy (h*s)).self_of_nhds
  have hz : ContDiffAt ℝ ∞ (Z d U h) (d.atR y (h*s)) :=
    (contDiffAt_const.mul ((hh.2 _ (subset_closure hx)).sub
      (hd.mean_smooth _ (subset_closure hx)))).div_const _
  refine (hz.comp (f := fun z => d.atR z (h*s)) y hr).sub (contDiffAt_const.mul (ContDiffAt.sum ?_))
  intro i _
  exact contDiffAt_const.mul ((hA.2.1 i y hy s).comp (f := fun z => (z,s)) y
    (contDiffAt_id.prodMk contDiffAt_const))

end Corner.ShapeTrace
