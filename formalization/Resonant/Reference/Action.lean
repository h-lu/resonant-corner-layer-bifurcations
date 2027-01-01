module
public import Resonant.Reference.Sample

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

/-- One letter differentiates in log h or in an ambient coordinate. -/
def actD : Option (Fin N) → Family N → Family N
  | none, f => fun h x => h * deriv (fun t => f t x) h
  | some i, f => fun h x => df (f h) (axis i) x

def cost (L : ℝ) : Option (Fin N) → ℝ
  | none => 0
  | some _ => L

def joint (f : Family N) := Function.uncurry f

def Nice (K : Set (E N)) (f : Family N) :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ K, ContDiffAt ℝ ∞ (joint f) (h,x)

/-- Even on a closed set we compare germs, to control all ambient derivatives. -/
def Near (K : Set (E N)) (f g : Family N) :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ K, joint f =ᶠ[𝓝 (h,x)] joint g

lemma small : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h ∧ h < 1 := Ioo_mem_nhdsGT zero_lt_one

lemma near_on (hk : K ⊆ O) (ho : IsOpen O)
    (he : ∀ h > 0, ∀ x ∈ O, f h x = g h x) : Near K f g := by
  filter_upwards [small] with h hh x hx
  exact ((isOpen_Ioi.prod ho).eventually_mem (show (h,x) ∈ Ioi 0 ×ˢ O from ⟨hh.1,hk hx⟩)).mono
    fun z hz => he _ hz.1 _ hz.2

lemma near_h (he : ∀ᶠ h in 𝓝[>] (0:ℝ), f h = g h) : Near K f g := by
  obtain ⟨b,hb,he⟩ := (nhdsGT_basis 0).mem_iff.mp he
  filter_upwards [Ioo_mem_nhdsGT hb] with h hh x _
  exact (continuousAt_fst.eventually (isOpen_Ioo.eventually_mem hh)).mono fun z hz =>
    congrFun (he hz) z.2

lemma act_congr (hfg : joint f =ᶠ[𝓝 (h,x)] joint g) (o : Option (Fin N)) :
    actD o f h x = actD o g h x := by
  cases o with
  | none =>
    have he : (fun t => f t x) =ᶠ[𝓝 h] fun t => g t x :=
      hfg.comp_tendsto (continuousAt_id.prodMk_nhds continuousAt_const)
    exact congrArg (h * ·) he.deriv_eq
  | some i =>
    have he : f h =ᶠ[𝓝 x] g h :=
      hfg.comp_tendsto (continuousAt_const.prodMk_nhds continuousAt_id)
    exact DFunLike.congr_fun he.fderiv_eq _

lemma Near.act (he : Near K f g) (o : Option (Fin N)) :
    Near K (actD o f) (actD o g) := by
  filter_upwards [he] with h hh x hx
  exact (hh _ hx).eventuallyEq_nhds.mono fun z hz => act_congr (h := z.1) (x := z.2) hz o

lemma Nice.congr (hf : Nice K f) (he : Near K f g) : Nice K g := by
  filter_upwards [hf,he] with _ hs he _ hx
  exact (hs _ hx).congr_of_eventuallyEq (he _ hx).symm

lemma at_x (hf : ContDiffAt ℝ ∞ (joint f) (h,x)) : ContDiffAt ℝ ∞ (f h) x :=
  hf.comp (f := fun y => (h,y)) x (contDiffAt_const.prodMk contDiffAt_id)

lemma at_h (hf : ContDiffAt ℝ ∞ (joint f) (h,x)) :
    ContDiffAt ℝ ∞ (fun t => f t x) h :=
  hf.comp (f := fun t => (t,x)) h (contDiffAt_id.prodMk contDiffAt_const)

lemma smooth_act (hf : ContDiffAt ℝ ∞ (joint f) (h,x)) (o : Option (Fin N)) :
    ContDiffAt ℝ ∞ (joint (actD o f)) (h,x) := by
  cases o with
  | none =>
    have hh : ContDiffAt ℝ ∞ (Function.uncurry (fun z : ℝ × E N => fun t => f t z.2))
        ((h,x),h) := hf.comp (f := fun z : (ℝ × E N) × ℝ => (z.2,z.1.2)) ((h,x),h)
      (contDiffAt_snd.prodMk contDiffAt_fst.snd)
    exact contDiffAt_fst.mul
      ((hh.fderiv (g := Prod.fst) (m := ∞) contDiffAt_fst (by simp)).clm_apply contDiffAt_const)
  | some i =>
    have hh : ContDiffAt ℝ ∞ (Function.uncurry (fun z : ℝ × E N => f z.1))
        ((h,x),x) := hf.comp (f := fun z : (ℝ × E N) × E N => (z.1.1,z.2)) ((h,x),x)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact (hh.fderiv (g := Prod.snd) (m := ∞) contDiffAt_snd (by simp)).clm_apply contDiffAt_const

lemma Nice.act (hf : Nice K f) (o : Option (Fin N)) : Nice K (actD o f) :=
  hf.mono fun _ hs _ hx => smooth_act (hs _ hx) _

lemma Nice.add (hf : Nice K f) (hg : Nice K g) : Nice K (f+g) := by
  filter_upwards [hf,hg] with h hf hg _ hx using (hf _ hx).add (hg _ hx)

lemma Nice.mul (hf : Nice K f) (hg : Nice K g) : Nice K (f*g) := by
  filter_upwards [hf,hg] with h hf hg _ hx using (hf _ hx).mul (hg _ hx)


lemma nearby_diff (hf : ContDiffAt ℝ ∞ (joint f) (h,x)) :
    ∀ᶠ z in 𝓝 (h,x), DifferentiableAt ℝ (joint f) z :=
  ((hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)).mono
    fun _ hz => hz.differentiableAt (by simp)

lemma d_h (hf : DifferentiableAt ℝ (joint f) (h,x)) :
    DifferentiableAt ℝ (fun t => f t x) h :=
  hf.comp (f := fun t => (t,x)) h (differentiableAt_id.prodMk (differentiableAt_const x))

lemma d_x (hf : DifferentiableAt ℝ (joint f) (h,x)) :
    DifferentiableAt ℝ (f h) x :=
  hf.comp (f := fun y => (h,y)) x ((differentiableAt_const h).prodMk differentiableAt_id)

lemma act_add (hf : Nice K f) (hg : Nice K g) (o : Option (Fin N)) :
    Near K (actD o (f+g)) (actD o f + actD o g) := by
  filter_upwards [hf,hg] with h hf hg x hx
  filter_upwards [nearby_diff (hf _ hx),nearby_diff (hg _ hx)] with ⟨t,y⟩ hf hg
  cases o with
  | none => exact (congrArg (t * ·) ((d_h hf).hasDerivAt.add (d_h hg).hasDerivAt).deriv).trans (mul_add ..)
  | some i => exact DFunLike.congr_fun ((d_x hf).hasFDerivAt.add (d_x hg).hasFDerivAt).fderiv _

lemma act_mul (hf : Nice K f) (hg : Nice K g) (o : Option (Fin N)) :
    Near K (actD o (f*g)) (actD o f * g + f * actD o g) := by
  filter_upwards [hf,hg] with h hf hg x hx
  filter_upwards [nearby_diff (hf _ hx),nearby_diff (hg _ hx)] with ⟨t,y⟩ hf hg
  cases o with
  | none =>
    refine (congrArg (t * ·) ((d_h hf).hasDerivAt.mul (d_h hg).hasDerivAt).deriv).trans ?_
    simp [joint,actD]
    ring
  | some i =>
    refine (DFunLike.congr_fun ((d_x hf).hasFDerivAt.mul (d_x hg).hasFDerivAt).fderiv (axis i)).trans ?_
    simp [joint,actD,df]
    ring

def logs (i : ℕ) (f : Family N) := fun h x => logD i (fun t => f t x) h

lemma logs_zero (f : Family N) : logs 0 f = f := by ext; simp [logs, logD]

lemma logs_succ (hf : ContDiffAt ℝ 1 (joint f) (h,x)) (i : ℕ) :
    logs (i+1) f h x = logs i (actD none f) h x := by
  unfold logs logD
  rw [iteratedDeriv_succ']
  apply Filter.EventuallyEq.iteratedDeriv_eq
  have ht : Tendsto (fun t => (h * Real.exp t,x)) (𝓝 (0:ℝ)) (𝓝 (h,x)) := by
    simpa using (show ContinuousAt (fun t => (h * Real.exp t,x)) 0 by fun_prop).tendsto
  filter_upwards [ht.eventually (hf.eventually (by simp))] with t ht
  have he := (d_h (ht.differentiableAt (by simp))).hasDerivAt.comp t ((Real.hasDerivAt_exp t).const_mul h)
  exact he.deriv.trans (mul_comm ..)

lemma Nice.logs_succ (hf : Nice K f) (i : ℕ) :
    Near K (logs (i+1) f) (logs i (actD none f)) := by
  filter_upwards [hf] with h hs x hx
  filter_upwards [((hs _ hx).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)] with ⟨t,y⟩ hy
  exact RefBuild.logs_succ hy i

end Corner.RefBuild
