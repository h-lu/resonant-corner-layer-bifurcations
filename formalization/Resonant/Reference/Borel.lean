module
public import Resonant.Reference.Partial

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}

variable {f g u w : Family N} {a b c L M : ℝ} {o : Option (Fin N)} {ι : Type}
variable {A B D : ℝ} {l : ℕ} {F G : ℕ → Family N} {θ : Line}

lemma Controlled.telescope (hf : Controlled d K L F) (hl : l ≤ j) :
    Est K L (l+2) (F j - F l) := by
  induction hl with
  | refl => rw [sub_self]; exact zero_est K L _
  | @step j h ih =>
    rw [← sub_add_sub_cancel _ (F j)]
    exact ((hf j).2.2.lower (by gcongr; exact h)).add ih

lemma Selected.remainder (hG : Selected d F G) (hf : Controlled d d.closed expo F)
    (l : ℕ) : Est d.closed expo (l+2) (assemble F G - F l) := by
  intro k
  let j := 4*(k+l+2)
  have ht := hG.tail_stage (k := k) (i := l+2) (l := j)
    (by unfold j; omega) (by unfold j; omega)
  push_cast at ht
  rw [← sub_add_sub_cancel _ (F j)]
  exact ht.add (hf.telescope (l := l) (j := j) (by unfold j; omega) k)

lemma Selected.neumann (hG : Selected d F G) (hf : Controlled d d.closed expo F)
    (hn : ∀ h > 0, Neumann d (F 0 h)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Neumann d (assemble F G h) := by
  filter_upwards [small,(hf 0).1.smooth] with h hh h0
  obtain ⟨j,hj⟩ := (hG.finite hh.1).exists
  rw [hj.eq_of_nhds]
  intro x hx n hu
  have hx' : x ∈ d.closed := frontier_subset_closure hx
  have hi (i : ℕ) := ((at_x ((hG.estimate i h hh.1).reg x hx')).differentiableAt
    (by simp)).hasFDerivAt
  have hG' := HasFDerivAt.sum (u := Finset.range j) (fun i _ => hi i)
  have hs := ((at_x (h0 x hx')).differentiableAt (by simp)).hasFDerivAt.add hG'
  rw [Pi.add_apply,Finset.sum_apply,hs.fderiv,add_apply,
    sum_apply,hn h hh.1 _ hx _ hu,zero_add]
  exact Finset.sum_eq_zero fun i _ => hG.boundary i h hh.1 _ hx _ hu

structure Summed (d : Data N) (F : ℕ → Family N) (f : Family N) : Prop where
  neumann : ∀ᶠ h in 𝓝[>] (0:ℝ), Neumann d (f h)
  bounded : Est d.closed expo 0 f
  rem : ∀ l : ℕ, Est d.closed expo (l+2) (f-F l)
  error : ∀ a : ℝ, Est d.closed expo a (Corner.residual d f)

lemma borel (hd : Geometry d) (hf : Controlled d d.closed expo F)
    (hn : ∀ i, ∀ h > 0, Neumann d (F i h)) : ∃ f, Summed d F f := by
  obtain ⟨G,hG⟩ := select_terms hf hn
  have hb := ((hG.remainder hf 0).lower (by norm_num : (0:ℝ) ≤ (0:ℕ)+2)).add (hf 0).1
  rw [sub_add_cancel] at hb
  refine ⟨assemble F G,hG.neumann hf (hn 0),hb,hG.remainder hf,fun a => ?_⟩
  obtain ⟨l,hl⟩ := exists_nat_gt (a+1)
  have he := residual_change hd.compact hd.mean_smooth expo_pos.le le_rfl (hf l).1 hb
    (hG.remainder hf l)
  rw [← sub_add_cancel (Corner.residual d (assemble F G)) (Corner.residual d (F l))]
  exact (he.lower (by linarith)).add ((hf l).2.1.lower (by linarith))

lemma Summed.smooth (hu : Summed d F f) : SmoothN d f :=
  hu.neumann.and hu.bounded.smooth

end Corner.RefBuild
