module
public import Resonant.AlmostFrame.Rotate

@[expose] public noncomputable section
namespace Corner.PacketGap
open Set Filter Topology MeasureTheory Meridian Packets
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : E k}
  {S : Scale} {P : Packets.System v M h}

variable {i : Fin r} {m : ℤ} {ξ η ζ : Packets.Coeff P.S r}

/-- The shift is absorbed in the coercive bound without any change of norm. -/
def shift (D : Problem S) (a : ℝ) : Problem S where
  T := plus S D.T (-a)
  symm := symm_plus D.symm _
  shift := D.shift + a
  coef := D.coef
  pos := D.pos
  bound x := by rw [plus_self]; linarith [D.bound x]

lemma shift_apply (D : Problem S) (a : ℝ) (x : graph S.A) :
    (shift D a).T x = D.T x - (a:ℂ) • base S x := by
  simp [shift,plus,sub_eq_add_neg]

def op (P : Packets.System v M h) (a : ℝ) (ξ : Packets.Coeff P.S r) :=
  P.operate ξ - coeffScale a (metric P.S ξ)

lemma at_mode (P : Packets.System v M h) (a : ℝ) (ξ : Packets.Coeff P.S r) (i : Fin r) (m : ℤ) :
    op P a ξ i m = (shift (P.mode i m) a).T (ξ i m) := (shift_apply ..).symm

lemma zero_iff : op P a ξ = 0 ↔ P.Eigen a ξ := sub_eq_zero

lemma real_shift (hξ : RealCoeff M ξ) (a : ℝ) : RealCoeff M (op P a ξ) :=
  (P.real_operate hξ).sub (hξ.metric.scale a)

lemma finite_shift (hξ : Sparse ξ) (a : ℝ) : Sparse (op P a ξ) :=
  (P.sparse_operate hξ).sub (hξ.metric.scale a)

lemma symmetric (hξ : Sparse ξ) (hη : Sparse η) (a : ℝ) :
    dot ξ (op P a η) = dot η (op P a ξ) := by
  rw [op,op,hξ.dot_sub,hη.dot_sub,dot_scale,dot_scale,metric_symm,P.op_symm]

lemma mirror (P : Packets.System v M h) (a : ℝ) (i : Fin r) (m : ℤ) (x : graph P.S.A) :
    (shift (P.mode i (-m)) a).T (reflect P.S x) =
      reflect P.S ((shift (P.mode i m) a).T x) := by
  rw [shift_apply,shift_apply,P.mode_reflect,reflect_base,reflect_sub,reflect_scale]

lemma mirror_solution {x y : graph P.S.A} (he : Preimage (shift (P.mode i m) a) x y) :
    Preimage (shift (P.mode i (-m)) a) (reflect P.S x) (reflect P.S y) := by
  obtain ⟨⟨z,hz⟩,he⟩ := he
  exact ⟨⟨reflect P.S z,by rw [mirror,hz]⟩,by
    rw [mirror,← reflect_sub,mirror,he,reflect_zero]⟩

lemma split (a : ℝ) (hr : RealCoeff M ξ) (hs : Sparse ξ) :
    ∃ η : Packets.Coeff P.S r, RealCoeff M η ∧ Sparse η ∧ P.Eigen a (ξ - op P a η) := by
  choose η he using fun i m => preimage_exists (shift (P.mode i m) a) (ξ i m)
  have hz (i : Fin r) (m : ℤ) (h : ξ i m = 0) : η i m = 0 := by
    have hh := he i m
    rw [h] at hh
    exact hh.zero
  refine ⟨η,fun i m => ⟨?_,fun hp hm => hz i m ((hr i m).2 hp hm)⟩,
    fun i => (hs i).subset (fun m hm h => hm (hz i m h)),zero_iff.mp ?_⟩
  · have hh := he i (-m)
    rw [(hr i m).1] at hh
    exact hh.unique (mirror_solution (he i m))
  · funext i m
    rw [at_mode,Pi.sub_apply,Pi.sub_apply,at_mode]
    exact (he i m).2

end Corner.PacketGap
