module
public import Resonant.Reference.PacketJet
public import Resonant.Reference.Region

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

variable {A B : Line} {a b c : ℝ} {γ δ : Field N} {W : Coeff N} {l : ℕ}

def modeAt (b : ℝ) (ρ : Field N) (V : Line) : Family N := fun h x => V (ρ x/h^b)

lemma Modes.log_step (h : Modes A) (b : ℝ) (ρ : Field N) :
    Near K (actD none (modeAt b ρ A))
      ((fun _ _ => -b) * modeAt b ρ (fun t => t * deriv A t)) := by
  have hu : Reg (univ : Set (E N)) (fun _ => A) :=
    fun _ _ _ => h.reg.contDiffAt.comp _ contDiffAt_snd
  refine near_on (subset_univ _) isOpen_univ fun t ht x hx => ?_
  have he := scan_log (ρ := ρ) hu hx ht b
  simp only [scan,sample,Pi.mul_apply,time,rd,iteratedDeriv_one] at he
  exact he

lemma Modes.space_step (h : Modes A) (hr : Smooth K ρ) (b : ℝ) (i : Fin N) :
    Near K (actD (some i) (modeAt b ρ A))
      (hpwr (-b) * fixed (df ρ (axis i)) * modeAt b ρ (deriv A)) := by
  filter_upwards [small] with t ht x hx
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds ht.1),
    (continuousAt_snd : ContinuousAt Prod.snd (t,x)).eventually
      (((hr _ hx).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp))] with ⟨u,y⟩ hu hy
  have h1 := ((hy.differentiableAt (by simp)).hasFDerivAt.const_mul (u^b)⁻¹)
  have h2 := (h.diff ((u^b)⁻¹ * ρ y)).hasDerivAt.comp_hasFDerivAt y h1
  have he := DFunLike.congr_fun h2.fderiv (axis i)
  simp only [Function.comp_def,inv_mul_eq_div] at he
  refine he.trans ?_
  simp [joint,hpwr,fixed,df,modeAt,Real.rpow_neg (le_of_lt (show 0 < u from hu)),div_eq_mul_inv]
  ring

lemma Modes.mode_est (h : Modes A) (hc : IsCompact K) (hr : Smooth K ρ)
    (hn : ∀ x ∈ K, 0 ≤ ρ x) (hb : 0 < b) :
    Est K b 0 (modeAt b ρ A) := by
  intro j
  induction j generalizing A with
  | zero =>
    obtain ⟨C,hC,hA⟩ := h.bounded
    refine ⟨?_,C,hC,?_⟩
    · filter_upwards [small] with t ht x hx
      exact h.reg.contDiffAt.comp (f := fun z : ℝ × E N => ρ z.2/z.1^b) (t,x)
        (((hr _ hx).comp (f := Prod.snd) (t,x) contDiffAt_snd).div
          (contDiffAt_fst.rpow_const_of_ne ht.1.ne') (Real.rpow_pos_of_pos ht.1 b).ne')
    filter_upwards [small] with t ht x hx
    rw [Real.rpow_zero,mul_one]
    exact hA _ (div_nonneg (hn _ hx) (Real.rpow_pos_of_pos ht.1 _).le)
  | succ j ih =>
    refine ⟨ih h,fun o => ?_⟩
    cases o with
    | none =>
      have he : Modes (fun t => t * deriv A t) := by simpa using h.weighted 1
      exact (((const_est K b (-b) j).mul (ih he)).lower (by simp [cost]) le_rfl).congr
        (h.log_step _ _).symm
    | some i =>
      have hp := (fixed_est hc (p := df ρ (axis i)) (NormalODE.SmoothOn.dir hr _)).loss hb.le
      exact ((((hpwr_est K b (-b) j).mul (hp j)).mul (ih h.der)).lower
        (by simp [cost]) le_rfl).congr (h.space_step hr _ _).symm

lemma Modes.flat_est (h : Modes A) (K : Set (E N)) (b : ℝ) :
    Est K 0 0 (modeAt b (fun _ => 1) A) := by
  intro j
  induction j generalizing A with
  | zero =>
    obtain ⟨C,hC,hA⟩ := h.bounded
    refine ⟨?_,C,hC,?_⟩
    · filter_upwards [small] with t ht x hx
      exact h.reg.contDiffAt.comp (f := fun z : ℝ × E N => 1/z.1^b) (t,x)
        (contDiffAt_const.div (contDiffAt_fst.rpow_const_of_ne ht.1.ne')
          (Real.rpow_pos_of_pos ht.1 b).ne')
    filter_upwards [small] with t ht x hx
    rw [Real.rpow_zero,mul_one]
    exact hA _ (div_nonneg zero_le_one (Real.rpow_pos_of_pos ht.1 _).le)
  | succ j ih =>
    refine ⟨ih h,fun o => ?_⟩
    cases o with
    | none =>
      have he : Modes (fun t => t * deriv A t) := by simpa using h.weighted 1
      exact (((const_est K 0 (-b) j).mul (ih he)).lower (by simp [cost]) le_rfl).congr
        (h.log_step _ _).symm
    | some i =>
      rw [show actD (some i) (modeAt b (fun _ => 1) A) = 0 by
        ext; unfold modeAt; simp [actD,df]]
      exact zero_est ..


variable {L : ℝ}

lemma Packet.estimate (h : Packet O Y) (hs : K ⊆ O) (hc : IsCompact K)
    (hl : 0 ≤ L) (he : ∀ A, Modes A → Est K L 0 (modeAt b ρ A)) :
    Est K L 0 (scan b ρ Y) := by
  induction h with
  | @wave p A hp hv =>
    have hz := ((fixed_est hc (p := p) (fun _ hx => hp _ (hs hx))).loss hl).mul (he _ hv)
    rw [add_zero] at hz
    exact hz
  | add _ _ hi hj => exact hi.add hj
  | congr _ he hi =>
    apply hi.congr
    refine Eventually.of_forall fun t x hx => ?_
    filter_upwards [(continuousAt_snd : ContinuousAt Prod.snd (t,x)).eventually
      (he x (hs hx))] with ⟨u,y⟩ hy
    exact congrFun hy _

lemma Packet.sample_est (h : Packet O Y) (hs : K ⊆ O) (hc : IsCompact K)
    (hr : Smooth K ρ) (hn : ∀ x ∈ K, 0 ≤ ρ x) (hb : 0 < b) :
    Est K b 0 (scan b ρ Y) :=
  h.estimate hs hc hb.le fun _ hv => hv.mode_est hc hr hn hb

lemma Packet.constant_est (h : Packet O Y) (hs : K ⊆ O) (hc : IsCompact K)
    (hr : ∀ x ∈ K, ρ =ᶠ[𝓝 x] fun _ => 1) (b : ℝ) :
    Est K 0 0 (scan b ρ Y) := by
  refine h.estimate hs hc le_rfl fun A hv => (hv.flat_est K b).congr ?_
  refine Eventually.of_forall fun t x hx => ?_
  filter_upwards [(continuousAt_snd : ContinuousAt Prod.snd (t,x)).eventually
    (hr x hx)] with ⟨u,y⟩ hy
  exact congrArg (fun r => A (r/u^b)) hy.symm

end Corner.RefBuild
