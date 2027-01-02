module
public import Resonant.Annulus.Compact
public import Resonant.Directional.First
public import Resonant.Outside.Collar
@[expose] public noncomputable section
namespace Corner.Annulus
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k J : ℕ} {a b c ρ r s t h C L γ ε K P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}

open Physical Outside

lemma strict_closure (hd : Geometry d) : d.closed ≠ d.surface := by
  obtain ⟨y,hy⟩ := hd.2.2.2.2.1
  obtain ⟨T⟩ := collar hd
  have hp := hd.tube.1
  have hr : |d.r₀/2| < d.r₀ := by rw [abs_of_pos (by positivity)]; linarith
  intro he
  have hx : d.atR y (d.r₀/2) ∈ d.closed := subset_closure (T.interior hd hy hr)
  rw [he] at hx
  exact T.away hd hy hr (by positivity) hx.2

lemma affine_first {X F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Set X} {G : ℝ → X → F} {v : X → F}
    (he : ∀ t x, x ∈ A → G t x = G 0 x + t • v x) :
    UniformFirst A G v := by
  apply Directional.of_remainder
  intro ε hε
  exact Eventually.of_forall fun t x hx => by
    rw [he t x hx,add_sub_cancel_left,sub_self,norm_zero]
    positivity

lemma variation (hd : Geometry d) (hg : Smooth d.closed g) (hf : Smooth d.closed f) :
    FieldVariation d d.closed (fun t : ℝ => g + t • f) f := by
  refine ⟨hf,affine_first ?_,Eventually.of_forall
    (fun t x hx => (hg x hx).add (contDiffAt_const.smul (hf x hx))),?_,
    fun he => (strict_closure hd he).elim⟩
  · intro t x _
    simp
  intro k
  apply affine_first
  intro t x hx
  simp only [zero_smul,add_zero]
  rw [iteratedFDeriv_add_apply ((hg x hx).of_le (by simp))
    ((show ContDiffAt ℝ ∞ (t • f) x from contDiffAt_const.smul (hf x hx)).of_le (by simp)),
    iteratedFDeriv_const_smul_apply ((hf x hx).of_le (by simp))]

lemma prior_move (p : Pulses N) (u w : Controls) (t : ℝ) (n : ℕ) :
    prior p (move u w t) n = prior p u n + t • prior p w n := by
  simp only [prior,term_move,Finset.sum_add_distrib,Finset.smul_sum]

lemma Terms.tail_move (q : Terms p) (hu : Box u) (hw : Box w) (t : ℝ) (n : ℕ) :
    tail p (move u w t) n = tail p u n + t • tail p w n := by
  unfold tail
  rw [q.affine hu hw,prior_move,smul_sub]
  abel

lemma square_of_affine {G : Controls → Field N} (hd : Geometry d)
    (hreg : ∀ u, Box u → Smooth d.closed (G u))
    (hb : ∀ u, Box u → ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ k (G u) x‖ ≤ b)
    (he : ∀ u w, Box u → Box w → ∀ t, G (move u w t) = G u + t • G w) :
    SquareJet d G k b := by
  refine fun u hu => ⟨hreg u hu,hb u hu,fun w hw => ⟨G w,?_,hb w hw⟩⟩
  simp only [he u w hu hw]
  exact variation hd (hreg u hu) (hreg w hw)

lemma Terms.square (q : Terms p) (hd : Geometry d) (n k : ℕ) :
    SquareJet d (fun u => tail p u n) k (rest p k n) :=
  square_of_affine hd (fun _ hu _ _ => (q.tail_reg hu n).contDiffAt)
    (fun _ hu x _ => q.tail_jet hu k n x) (fun _ _ hu hw t => q.tail_move hu hw t n)


end Corner.Annulus
