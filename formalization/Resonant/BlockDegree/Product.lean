module
public import Resonant.BlockDegree.Join

@[expose] public noncomputable section
namespace Corner.BlockDegree
open Set Filter Topology Metric 
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open BallZero PacketParts
open CenterRank (single)
variable {k n m j r : ℕ} {x y : E k} {a b c h t ε K J T S : ℝ}
  {q : Fin r → ℕ} {D : ∀ l, E k →L[ℝ] E (q l)}
  {v : Normal} {M : Fin r → Cylinder} {A : Set ℝ}
  {e : Fin k → Packet r} {e₀ : ∀ l, Fin (q l) → Packet 1}
  {Φ : E k → ℝ} {F : ∀ l, E (q l) → ℝ} {l : Fin r}

def potential (D : ∀ l, E k →L[ℝ] E (q l)) (F : ∀ l, E (q l) → ℝ) (x : E k) :=
  ∑ l, F l (D l x)

lemma fourth (D : ∀ l, E k →L[ℝ] E (q l)) (hf : ∀ l, Fourth (F l)) :
    Fourth (potential D F) := by
  refine ⟨ContDiff.sum (fun i _ => (hf i).smooth.comp (D i).contDiff),fun s x => ?_⟩
  unfold potential
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul,(hf l).scale]

lemma grad (D : ∀ l, E k →L[ℝ] E (q l)) (hf : ∀ l, Fourth (F l)) (x : E k) :
    gradient (potential D F) x = join D (fun l => gradient (F l) (D l x)) := by
  have hd (l) := ((hf l).smooth.differentiable (by simp) (D l x)).hasFDerivAt.comp x
    (D l).hasFDerivAt
  have he := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i)
  apply ext_inner_right ℝ
  intro y
  rw [inner_gradient_left,inner_join,show fderiv ℝ (potential D F) x = _ from he.fderiv,
    sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [inner_gradient_left]; rfl

lemma product (H : Split v M h A e e₀ D) (hf : ∀ l, Alive (F l) a) (ha : 0 < a) :
    Alive (potential D F) (a * (1 / (r+1:ℝ))^3) := by
  have hd l := (hf l).toFourth
  choose G hc hg using fun l => (hf l).hom
  let J (t : ℝ) (x : E k) := join D (fun i => G i t (D i x))
  refine ⟨fourth D hd,⟨J,?_,fun x => ⟨?_,?_,?_⟩⟩,fun x hx => ?_⟩
  · unfold Function.uncurry J join
    apply continuous_finsetSum
    intro l _
    exact (D l).adjoint.continuous.comp
      ((hc l).comp (continuous_fst.prodMk ((D l).continuous.comp continuous_snd)))
  · rw [grad D hd]; unfold J
    exact congrArg (join D) (funext fun i => (hg i _).1)
  · unfold J
    rw [← recover H x]
    simp only [extract H]
    exact congrArg (join D) (funext fun i => (hg i _).2.1)
  · intro hx t ht he
    apply hx
    rw [← recover H x]
    have hh (l : Fin r) : D l x = 0 := by
      by_contra hn
      apply (hg l _).2.2 hn t ht
      rw [← extract H (fun i => G i t (D i x)) l, show join D _ = 0 from he,map_zero]
    simp [hh,join]
  obtain ⟨l,hl⟩ := large H hx
  rw [grad D hd]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 3) ha.le)
    (((hf l).all _).trans ?_)
  simpa only [extract H] using bound H (join D (fun l => gradient (F l) (D l x))) l

end Corner.BlockDegree
