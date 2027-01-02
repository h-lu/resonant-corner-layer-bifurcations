module
public import Resonant.NormalODE.Family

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


open Tangential.LineForm Energy
variable {W : Weight} {a b : X → graph W} {δ : ℝ}

lemma Reg.joint (h : Reg O F) (k : ℕ) : Joint O F k :=
  fun z hz => ((h z.1 hz.1 z.2).of_le (by simp)).contDiffWithinAt

lemma SmoothOn.coefficient (hp : SmoothOn O p) : Reg O (coeff p) :=
  fun x hx s => (hp _ hx).comp (f := Prod.fst) (x,s) contDiffAt_fst

lemma Joint.down (h : Joint O F (k+1)) : Joint O F k :=
  ContDiffOn.of_le h (by simp)

lemma Joint.pd_joint (h : Joint O F (k+1)) (ho : IsOpen O) (e : X) :
    Joint O (pd F e) k := by
  have hd := ContDiffOn.fderiv_of_isOpen (m := k) h (ho.prod isOpen_univ) (by simp)
  apply (hd.clm_apply (contDiffOn_const (c := (e,(0:ℝ))))).congr
  rintro ⟨x,s⟩ ⟨hx,_⟩
  have ht : HasFDerivAt (fun y : X => (y,s)) (ContinuousLinearMap.inl ℝ X ℝ) x :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const s _)
  have hh := ((h.at_pair ho hx s).differentiableAt (by simp)).hasFDerivAt.comp x ht
  exact DFunLike.congr_fun hh.fderiv _

lemma Joint.source (hu : Joint O (read a) k) (hb : SmoothOn O b)
    (hs : Joint O (read b) (k+1)) (hp : SmoothOn O p) (ho : IsOpen O) (e : X) :
    Joint O (read (df b e - df p e • a)) k := by
  have h1 := hs.pd_joint ho e
  have h2 := ContDiffOn.mul ((hp.dir e).coefficient.joint k) hu
  apply (ContDiffOn.sub h1 h2).congr
  rintro ⟨x,s⟩ ⟨hx,_⟩
  change value W s (df b e x - df p e x • a x) = pd (read b) e x s - df p e x * read a x s
  rw [hb.partial hx,map_sub,map_smul,smul_eq_mul]
  rfl

lemma Family.slope (h : Family O W δ p F a b) (hs : Shift V W δ) (hV : Matched V)
    (ho : IsOpen O) (hp : SmoothOn O p) (hf : Bound O (-1) F)
    (hu : Joint O (read a) k) (hb : Joint O (read b) k) :
    Joint O (fun x => deriv (read a x)) k := by
  have hq := (shifted_symbol hV hp ho).reg.joint k
  refine hu.slope ho ?_ fun x hx => (h.equation hs hf hx).1
  apply (ContDiffOn.sub (ContDiffOn.mul hq hu) (ContDiffOn.add (hf.reg.joint k) hb)).congr
  rintro ⟨x,s⟩ ⟨hx,_⟩
  have hd := congrFun (h.equation hs hf hx).second s
  simpa only [Function.uncurry,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,shifted,
    rd,iteratedDeriv_succ,iteratedDeriv_zero] using! hd

variable [FiniteDimensional ℝ X]

lemma Family.joint (h : Family O W δ p F a b) (hs : Shift V W δ) (hV : Matched V)
    (ho : IsOpen O) (hp : SmoothOn O p) (hf : Bound O (-1) F)
    (ha : SmoothOn O a) (hb : SmoothOn O b) (hj : Joint O (read b) k) :
    Joint O (read a) k := by
  induction k generalizing F a b with
  | zero =>
    rw [Joint,Nat.cast_zero,contDiffOn_zero]
    exact fun z hz => (read_cont ha hz.1 z.2).continuousWithinAt
  | succ k ih =>
    have hu := ih h hf ha hb hj.down
    have h1 := h.slope hs hV ho hp hf hu hj.down
    have hd (x) (hx : x ∈ O) (s) := (h.equation hs hf hx).1.differentiable (by decide) s
    rw [Joint,Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen (ho.prod isOpen_univ),
      contDiffOn_clm_apply]
    refine ⟨fun z hz => (read_diff ha hz.1 (hd _ hz.1 z.2)).differentiableWithinAt,by simp,?_⟩
    rintro ⟨e,t⟩
    have hm : SmoothOn O (df b e - df p e • a) :=
      fun x hx => (hb.dir e _ hx).sub ((hp.dir e _ hx).smul (ha _ hx))
    have he := ih (h.dir ho hp hf ha hb e) (hf.dir e) (ha.dir e) hm
      (hu.source hb hj hp ho e)
    apply (ContDiffOn.add he (contDiffOn_const.mul h1)).congr
    rintro ⟨x,s⟩ ⟨hx,_⟩
    exact read_deriv ha hx (hd _ hx _) e t

lemma graph_reg (h : ∀ x ∈ O, Forced (a x) (δ-p x) (load F x))
    (hs : Shift V W δ) (hV : Matched V) (ho : IsOpen O) (hp : SmoothOn O p)
    (hf : Bound O (-1) F) (ha : SmoothOn O a) : Reg O (read a) := by
  have hz : Family O W δ p F a 0 := by
    intro x hx
    simpa using h x hx
  have hj (k : ℕ) : Joint O (read (0 : X → graph W)) k := by
    apply (contDiffOn_const (c := (0:ℝ))).congr
    rintro ⟨x,s⟩ _
    exact map_zero (value W s)
  have hr : ContDiffOn ℝ ∞ (Function.uncurry (read a)) (O ×ˢ univ) :=
    contDiffOn_infty.mpr fun k => hz.joint hs hV ho hp hf ha (fun _ _ => contDiffAt_const) (hj k)
  exact fun x hx s => hr.contDiffAt ((ho.prod isOpen_univ).mem_nhds ⟨hx,trivial⟩)

end Corner.NormalODE
