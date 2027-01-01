module
public import Resonant.NormalODE.ScaleLine
public import Resonant.NormalODE.Direct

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


variable {v : Normal} {r : ℝ} {c : X → ℝ}

def lifted (F : X → Line) (p : X → ℝ) := fun x => pull (p x) (F x)

lemma Both.lifted (h : Both O m F) (ho : IsOpen O) (hp : Positive O p) :
    Both O m (NormalODE.lifted F p) := by
  have hc (x) (hx : x ∈ O) : ContDiffAt ℝ ∞ (fun y => (p y ^ 2)⁻¹) x :=
    ((hp.1 _ hx).pow _).inv (pow_ne_zero _ (hp.2 _ hx).ne')
  exact (h.dilate ho hp.inverse).by_coeff hc ho

lemma solve_tilt (hr : 0 < r) (hV : Matched V) (hn : RegularShift V 0)
    {w : Line} (hs : ContDiff ℝ 2 u) (hu : PolynomialGrowth u)
    (he : ∀ s, A (scaled V r) u s = f s)
    (hs' : ContDiff ℝ 2 w) (hu' : PolynomialGrowth w)
    (he' : ∀ s, A (scaled V r) w s = f s) : u = w := by
  have h := unshifted_unique (f := pull r f) hV hn
    (push_smooth r⁻¹ hs) (push_poly (inv_pos.mpr hr) hu) (fun t => by rw [A_pull hr hs,he,pull])
    (push_smooth r⁻¹ hs') (push_poly (inv_pos.mpr hr) hu') (fun t => by rw [A_pull hr hs',he',pull])
  rw [← push_inverse (inv_pos.mpr hr) u,← push_inverse (inv_pos.mpr hr) w,h]

variable [FiniteDimensional ℝ X]

lemma scaled_direct (hV : Matched V) (ho : IsOpen O) (hp : Positive O p)
    (hq : SmoothOn O q) (hn : ∀ x ∈ O, RegularShift (scaled V (p x)) (q x))
    (hf : Both O (-1) F) :
    ∃ U, (∀ x ∈ O, ShiftedSolve (scaled V (p x)) (F x) (U x) (q x) ∧
        ∀ w, ShiftedSolve (scaled V (p x)) (F x) w (q x) → w = U x) ∧
      (∀ m : ℤ, Both O m F → Both O (m-1) U) := by
  have hs : SmoothOn O (fun x => q x / p x ^ 2) :=
    fun x hx => (hq _ hx).div ((hp.1 _ hx).pow _) (pow_ne_zero _ (hp.2 _ hx).ne')
  obtain ⟨Y,hy,he⟩ := direct hV ho hs
    (fun x hx => (regular_iff (hp.2 x hx)).mp (hn _ hx)) (hf.lifted ho hp).bound
  refine ⟨stretch Y p,fun x hx => ?_,fun m H => (he m (H.lifted ho hp)).dilate ho hp⟩
  have hu := solve_push (f := F x) (hp.2 x hx) (hy x hx).1
  exact ⟨hu,fun w hw => hw.unique hu (hn _ hx)⟩

lemma scaled_ground (hv : Calibrated v) (ho : IsOpen O) (hp : Positive O p)
    (hc : ∀ x ∈ O, 0 < c x) (hf : Schwartz O F)
    (horth : ∀ x ∈ O, OrthogonalLine (fun s => c x * v.φ (p x*s)) (F x)) :
    ∃ U, Schwartz O U ∧ ∀ x ∈ O,
        let eqn := fun w => ShiftedSolve (scaled v.lower (p x)) (F x) w (v.a * p x ^ 2) ∧
          OrthogonalLine (fun s => c x * v.φ (p x*s)) w
        eqn (U x) ∧ ∀ w, eqn w → w = U x := by
  have hg : Schwartz O (lifted F p) := fun m => (hf m).lifted ho hp
  have hz (x) (hx : x ∈ O) : OrthogonalLine v.φ (lifted F p x) := by
    have h := undo_orthogonal (hp.2 _ hx) (hc _ hx) (horth _ hx)
    refine ⟨?_,?_⟩
    · simpa only [lifted,pull,push,mul_assoc] using h.1.const_mul ((p x^2)⁻¹)
    · simpa only [lifted,pull,push,mul_assoc,integral_const_mul] using
        congrArg (fun t => (p x ^ 2)⁻¹ * t) h.2 |>.trans (mul_zero _)
  obtain ⟨Y,hy,he⟩ := ground hv ho hg hz
  refine ⟨stretch Y p,fun m => (hy m).dilate ho hp,fun x hx => ?_⟩
  have hr := hp.2 x hx
  have hd := (he _ hx).1
  have hi : v.a * p x^2 / p x^2 = v.a := mul_div_cancel_right₀ _ (pow_ne_zero _ hr.ne')
  refine ⟨⟨solve_push hr (by rw [hi]; exact hd.1),push_orthogonal hr _ hd.2⟩,fun w hw => ?_⟩
  have hw' := solve_pull hr hw.1
  rw [hi] at hw'
  have he' := (he _ hx).2 _ ⟨hw',undo_orthogonal hr (hc _ hx) hw.2⟩
  rw [← push_inverse (inv_pos.mpr hr) w,he',inv_inv]
  rfl

def Exact (V f u : Line) :=
  ContDiff ℝ 2 u ∧ PolynomialGrowth u ∧ ∀ s, A V u s = f s

lemma small (hV : Matched V) (hn : RegularShift V 0) (ho : IsOpen O)
    (hp : Positive O p) (hf : Both O m F) (hm : m ≤ -1) :
    ∃ U, Both O (m-1) U ∧ ∀ x ∈ O, Exact (scaled V (p x)) (F x) (U x) := by
  obtain ⟨U,hu,he⟩ := scaled_direct hV ho hp (q := fun _ => 0)
    (fun _ _ => contDiffAt_const) (fun x hx => (regular_iff (hp.2 _ hx)).mpr
      (by rw [zero_div]; exact hn)) (hf.mono hm)
  exact ⟨U,he m hf,fun x hx => ⟨(hu x hx).1.1,(he m hf).bound.growth hx,
    fun s => by simpa using (hu x hx).1.2.2 s⟩⟩

end Corner.NormalODE
