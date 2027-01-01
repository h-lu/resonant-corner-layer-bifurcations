module
public import Resonant.NormalODE.Regularity
public import Resonant.NormalODE.Spectrum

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
variable [FiniteDimensional ℝ X]
variable {W : Weight} {δ : ℝ} {a : X → graph W} {v : Normal}

def resolve (W : Weight) (P : H) (δ : ℝ) (p : X → ℝ) (F : X → Line) :=
  fun x => inv W P (δ-p x) (load F x)

lemma resolve_smooth {P : H}
    (hi : ∀ x ∈ O, (form W (δ-p x) P).IsInvertible)
    (ho : IsOpen O) (hp : SmoothOn O p) (hf : Bound O (-1) F) :
    SmoothOn O (resolve W P δ p F) := by
  intro x hx
  exact (inv_smooth (hi x hx) (load F x)).comp (f := fun x => (δ-p x,load F x)) x
    ((contDiffAt_const.sub (hp _ hx)).prodMk ((hf.load_smooth ho).contDiffAt (ho.mem_nhds hx)))

lemma resolve_properties (hs : Shift V W δ) (hV : Matched V)
    (ho : IsOpen O) (hp : SmoothOn O p) (hf : Bound O (-1) F)
    (ha : SmoothOn O a) (h : ∀ x ∈ O, Forced (a x) (δ-p x) (load F x)) :
    (∀ x ∈ O, ShiftedSolve V (F x) (read a x) (p x)) ∧
    (∀ m : ℤ, Both O m F → Both O (m-1) (read a)) := by
  have hu := graph_reg h hs hV ho hp hf ha
  have he (x) (hx : x ∈ O) : ShiftedSolve V (F x) (read a x) (p x) :=
    ((h x hx).classical hs (hf.reg.slice hx).continuous (hf.ae hx)).1
  refine ⟨he,fun m H => ?_⟩
  have eq := normal_equation (p := p) (F := F) (U := read a) (O := O) (V := V)
    fun x hx => (he x hx).2.2
  exact eq.symbol ho (fun _ hσ => shifted_rises hV hp hσ) (shifted_symbol hV hp ho)
    H hu (ha.moderate ho (fun _ _ => rfl))

lemma direct (hV : Matched V) (ho : IsOpen O) (hp : SmoothOn O p)
    (hn : ∀ x ∈ O, RegularShift V (p x)) (hf : Bound O (-1) F) :
    ∃ U, (∀ x ∈ O, ShiftedSolve V (F x) (U x) (p x) ∧
        ∀ w, ShiftedSolve V (F x) w (p x) → w = U x) ∧
      (∀ m : ℤ, Both O m F → Both O (m-1) U) := by
  obtain ⟨W,δ,hs⟩ := shift hV
  have hi := fun x hx => regular_inv hs (hn x hx)
  let a := resolve W 0 δ p F
  have ha : SmoothOn O a := resolve_smooth hi ho hp hf
  have h (x) (hx : x ∈ O) : Forced (a x) (δ-p x) (load F x) :=
    cert (inv_eq (hi x hx) _) (inner_zero_left _)
  obtain ⟨he,hm⟩ := resolve_properties hs hV ho hp hf ha h
  exact ⟨_,fun x hx => ⟨he _ hx,fun _ hw => hw.unique (he _ hx) (hn x hx)⟩,hm⟩

omit [FiniteDimensional ℝ X] in
lemma schwartz_gain (hf : Schwartz O F)
    (h : ∀ m : ℤ, Both O m F → Both O (m-1) U) : Schwartz O U := by
  intro m
  simpa using h (m+1) (hf _)

lemma ground (hv : Calibrated v) (ho : IsOpen O) (hf : Schwartz O F)
    (horth : ∀ x ∈ O, OrthogonalLine v.φ (F x)) :
    ∃ U, Schwartz O U ∧ ∀ x ∈ O,
        let eqn := fun w => ShiftedSolve v.lower (F x) w v.a ∧ OrthogonalLine v.φ w
        eqn (U x) ∧ ∀ w, eqn w → w = U x := by
  obtain ⟨W,δ,hs⟩ := shift hv.lower
  obtain ⟨P,hP,hn,he⟩ := ground_node hv hs
  let a := resolve W (J W P) δ (fun _ : X => v.a) F
  have hi := ground_inv hv hs hP hn he
  have hp : SmoothOn O (fun _ => v.a) := fun _ _ => contDiffAt_const
  have hF := (hf (-1)).bound
  have ha : SmoothOn O a := resolve_smooth (fun _ _ => hi) ho hp hF
  have hu (x : X) : form W (δ-v.a) (J W P) (a x) = jdual W (load F x) :=
    inv_eq hi _
  have hz (x) (hx : x ∈ O) : ⟪J W P,J W (a x)⟫ = 0 :=
    form_perp hn he (hu x) ((ortho_mem (hF.ae hx) hP).mp (horth _ hx))
  obtain ⟨hsol,hm⟩ := resolve_properties hs hv.lower ho hp hF ha
    (fun x hx => cert (hu x) (hz _ hx))
  refine ⟨_,schwartz_gain hf hm,fun x hx => ?_⟩
  have hor : OrthogonalLine v.φ (read a x) :=
    (ortho_mem (rep_ae (a x)) hP).mpr (by rw [real_inner_comm]; exact hz x hx)
  exact ⟨⟨hsol _ hx,hor⟩,fun w hw => ortho_unique hv hw.1 hw.2 (hsol _ hx) hor⟩

end Corner.NormalODE
