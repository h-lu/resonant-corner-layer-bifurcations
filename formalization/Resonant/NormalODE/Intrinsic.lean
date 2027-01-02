module
public import Resonant.NormalODE.Rebased

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {N i j k l : ℕ} {d : Data N} {y : E N} {g : Field N}
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a : X} {b : Y} {s : ℝ}
    {F : E N × X → Line} {G : X → Line}
    {O K P : Set (E N × X)} {z : E N × X} {σ t : ℝ} {m : ℤ} {π : E N → E N}


/-- Intrinsic estimates at a fixed normal derivative order. -/
def Intr (d : Data N) (O : Set (E N × X)) (σ : ℝ) (m : ℤ) (F : E N × X → Line) (j : ℕ) :=
  ∀ K ⊆ overSurface d O, IsCompact K → ∀ i l, ∃ C > 0, ∀ᶠ t in atTop,
    ∀ z ∈ K, ∀ w : Fin l → X, (∀ b, ‖w b‖ ≤ 1) → ParamMixed d F i j l z (σ*t) w ≤ C*t^m

lemma Intr.size (h : Intr d O σ m F j) (ht : Retract d π O P)
    (hf : Reg (overSurface d O) F) (I : Fin i → Fin N) (w : Fin l → X)
    (hw : ∀ b, ‖w b‖ ≤ 1) :
    Size P σ m (liftBlock d π (axes I) (rd (pj F w) j)) := by
  intro K hk hc
  have hg : IsCompact (foot π '' K) := hc.image_of_continuousOn
    (fun z hz => (ht.base (hk hz)).continuousAt.continuousWithinAt)
  obtain ⟨C,hC,hb⟩ := h _ (image_subset_iff.mpr (fun _ hz => ht.lands (hk hz))) hg i l
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with t hb z hz
  refine le_trans ?_ (hb _ (mem_image_of_mem _ hz) w hw)
  rw [show foot π z = (π z.1,z.2) from rfl, block_norm i j w
    (ht.normal _ (hk hz)) (hf _ (ht.lands (hk hz)) _),
    Real.le_sqrt (abs_nonneg _) (by positivity),sq_abs]
  exact Finset.single_le_sum (f := fun J : Fin i → Fin N =>
    (block d (axes J) (rd (pj F w) j) (π z.1,z.2) (σ*t))^2)
    (fun J _ => sq_nonneg _) (Finset.mem_univ I)

section
variable {A B : X → Line} {U : Set X} {p : X → ℝ}

def Stage (U : Set X) (σ : ℝ) (m : ℤ) (A : X → Line) (k : ℕ) :=
  Reg U A ∧ Rates U σ m A k

lemma Stage.add (h : Stage U σ m A k) (g : Stage U σ m B k) (ho : IsOpen U) :
    Stage U σ m (A+B) k := ⟨h.1.add g.1,h.2.add g.2 ho h.1 g.1⟩

lemma Stage.congr (h : Stage U σ m A k) (ho : IsOpen U) (he : EqOn B A U) :
    Stage U σ m B k := ⟨h.1.congr ho he,h.2.congr ho he⟩

lemma Stage.mul (h : Stage U σ m A k) (ho : IsOpen U) (hp : ∀ x ∈ U, ContDiffAt ℝ ∞ p x) :
    Stage U σ m (coeff p * A) k := by
  have c := coefficient (σ := σ) hp
  exact ⟨c.reg.mul h.1,by simpa only [zero_add] using (c.rates k).mul h.2 ho c.reg h.1⟩

lemma Stage.sum {ι : Type} {u : Finset ι} {f : ι → X → Line} (ho : IsOpen U)
    (h : ∀ a, Stage U σ m (f a) k) : Stage U σ m (∑ a ∈ u, f a) k := by
  induction u using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨(zero U σ m).reg,(zero U σ m).rates _⟩
  | @insert i u hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih ho

end

lemma axes_cons (I : Fin i → Fin N) (b : Fin N) :
    axes (Fin.cons b I) = Fin.cons (axis b) (axes I) := by
  ext a
  cases a using Fin.cases <;> simp [axes]

lemma norm_dir (e : X) : ‖NormedSpace.normalize e‖ ≤ 1 := by
  by_cases h : e = 0
  · simp [h]
  exact (NormedSpace.norm_normalize_eq_one_iff.mpr h).le


lemma Intr.stage (h : Intr d O σ m F j) (ht : Retract d π O P)
    (hf : Reg (overSurface d O) F) (I : Fin i → Fin N) (w : Fin l → X)
    (hw : ∀ b, ‖w b‖ ≤ 1) (k : ℕ) :
    Stage P σ m (liftBlock d π (axes I) (rd (pj F w) j)) k := by
  induction k generalizing i l with
  | zero => exact ⟨ht.blocks ((hf.pj w).line j) _,h.size ht hf I w hw⟩
  | succ k ih =>
    refine ⟨ht.blocks ((hf.pj w).line j) _,h.size ht hf I w hw,?_⟩
    rintro ⟨e,a⟩
    have hx : Stage P σ m (pd (liftBlock d π (axes I) (rd (pj F w) j)) (e,0)) k := by
      refine Stage.congr (Stage.add (Stage.sum ht.op ?_) (Stage.sum ht.op ?_) ht.op)
        ht.op (ht.tangent_rule ((hf.pj w).line j) _ e)
      · exact fun J => (ih J w hw).mul ht.op fun _ hz => ht.wt_smooth_at _ _ _ hz
      · intro b
        have he := ih (Fin.cons b I) w hw
        rw [axes_cons] at he
        exact he.mul ht.op fun _ hz => ht.foot_smooth_at _ _ hz
    let u := NormedSpace.normalize a
    have hu : ∀ b, ‖Fin.cons (α := fun _ => X) u w b‖ ≤ 1 := by
      rw [Fin.forall_fin_succ]
      simpa only [Fin.cons_zero,Fin.cons_succ] using And.intro (norm_dir a) hw
    have ha := (ih I (Fin.cons u w) hu).congr ht.op (ht.param_rule hf _ w u _)
    refine ((hx.add (ha.mul ht.op (p := fun _ => ‖a‖) (fun _ _ => contDiffAt_const))
      ht.op).congr ht.op ?_).2
    intro z _
    ext t
    simp only [Pi.add_apply,Pi.mul_apply,coeff,pd]
    rw [← smul_eq_mul,← map_smul,← map_add]
    simp [u,NormedSpace.norm_smul_normalize]

lemma Intr.order (h : Intr d O σ m F j) (ht : Retract d π O P)
    (hf : Reg (overSurface d O) F) : Order P σ m (rd (F ∘ foot π) j) := by
  refine ⟨(ht.reg hf).line _,fun k => ?_⟩
  have hh := h.stage ht hf (Fin.elim0 : Fin 0 → Fin N) (Fin.elim0 : Fin 0 → X)
    (fun b => b.elim0) k
  rw [pj_zero] at hh
  exact hh.2

end Corner.NormalODE
