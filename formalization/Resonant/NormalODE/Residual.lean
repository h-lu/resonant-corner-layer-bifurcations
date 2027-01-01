module
public import Resonant.NormalODE.Balance

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O K : Set X} {x y e : X} {F G U : X → Line} {σ t s : ℝ}
    {m n : ℤ} {i j k l : ℕ} {p q : X → ℝ} {u f V : Line}


variable {a b : Series X}

def LinearEnds (O : Set X) (p : X → ℝ) (U : X → Line) :=
  ∀ σ, Side σ → ∀ n : ℤ, Symbol O σ n (U - model p σ)

lemma LinearEnds.symbol (h : LinearEnds O p U) (hp : Positive O p) (ho : IsOpen O) :
    Both O 1 U := by
  intro σ hσ
  have hh : Symbol O σ 1 (model p σ) := (cap_symbol O hσ _).by_coeff hp.1 ho
  simpa only [sub_add_cancel] using (h σ hσ 1).plus hh ho

lemma act_sum (h : Reg O F) (g : Reg O G) (U : X → Line) (hx : x ∈ O) :
    act U (F+G) x = (act U F + act U G) x := by
  ext s
  simp only [act,A,Pi.add_apply]
  rw [iteratedDeriv_add (n := 2) ((h.slice hx).of_le (by simp)).contDiffAt
    ((g.slice hx).of_le (by simp)).contDiffAt]
  ring

lemma act_sub (h : Reg O F) (g : Reg O G) (U : X → Line) (hx : x ∈ O) :
    act U (F-G) x = (act U F - act U G) x := by
  ext s
  simp only [act,A,Pi.sub_apply]
  rw [iteratedDeriv_sub (n := 2) ((h.slice hx).of_le (by simp)).contDiffAt
    ((g.slice hx).of_le (by simp)).contDiffAt]
  ring

lemma Regular.one_side (h : Regular O a) (ho : IsOpen O) (hσ : Side σ) (m : ℤ) (l : ℕ) :
    Symbol O σ m (part σ m a l) :=
  Symbol.sum ho fun k _ => (h.term ho hσ m k).mono (by omega)

lemma Regular.far_side (h : Regular O a) (ho : IsOpen O) (hσ : Side σ) (m n : ℤ) (l : ℕ) :
    Symbol O σ n (part (-σ) m a l) :=
  Symbol.sum ho fun k _ => h.other ho hσ m n k

lemma Recurrence.remainder (h : Recurrence O p m a b) (hp : Positive O p) (ho : IsOpen O)
    (hU : LinearEnds O p U) (ha : Regular O a) (hb : Regular O b) (l : ℕ) :
    Both O (m-l) (poly m a l - act U (poly (m-1) b l)) := by
  intro σ hσ
  have h1 := hb.one_side ho hσ (m-1) l
  have h2 := hb.far_side ho hσ (m-1) (m-l-1) l
  have he := ((hU σ hσ (1-l)).mul h1 ho).by_coeff (p := fun _ => 2)
    (fun _ _ => contDiffAt_const) ho
  rw [show (1:ℤ)-l+(m-1) = m-l by omega] at he
  have hr := (ha.far_side ho hσ m (m-l) l).minus (((hU.symbol hp ho) σ hσ).act h2 ho) ho
  refine (((cancelled h hp ho ha hb hσ l).minus he ho).plus hr ho).congr ho fun x hx => ?_
  rw [poly_side hσ,poly_side hσ,Pi.sub_apply,act_sum h1.reg h2.reg _ hx]
  ext s
  simp only [act,A,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,coeff]
  ring

lemma ExpansionAt.residual (h : ExpansionAt O m a F) (hp : Positive O p) (ho : IsOpen O)
    (hU : LinearEnds O p U) (hb : Regular O b) (hrec : Recurrence O p m a b) (l : ℕ) :
    Both O (m-l) (F - act U (poly (m-1) b l)) := by
  have H := (h.2 l).plus (hrec.remainder hp ho hU h.1 hb l) ho
  rwa [sub_add_sub_cancel] at H

lemma ExpansionAt.formal_inverse (h : ExpansionAt O m a F) (hp : Positive O p) (ho : IsOpen O)
    (hU : LinearEnds O p U) : ∃ b, Regular O b ∧ Recurrence O p m a b ∧
      ∀ l : ℕ, Both O (m-l) (F - act U (poly (m-1) b l)) := by
  have hb := divide_regular hp h.1 m
  have he := divide_recurrence hp m a
  exact ⟨_,hb,he,h.residual hp ho hU hb he⟩

end Corner.NormalODE
