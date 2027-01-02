module
public import Resonant.Reference.TraceCov
public import Resonant.Reference.LogCalc

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y e : E N} {r h s t σ a b : ℝ} {i j k l n : ℕ}
variable {m : Mode} {F G : TraceFn N} {w u : ℝ → Line} {o : Letter N} {z : Coord N}

def logAt (i : ℕ) (F : TraceFn N) (z : Coord N) :=
  logD i (fun t => F (t,z.2)) z.1
def fastAt (k : ℕ) (F : TraceFn N) (z : Coord N) :=
  iteratedDeriv k (fun t => F (z.1,z.2.1,t)) z.2.2

lemma logAt_succ (m : Mode) (hf : ContDiffAt ℝ 1 F z) (i : ℕ) :
    logAt (i+1) F z = logAt i (stepD m .scale F) z := by
  unfold logAt logD
  rw [iteratedDeriv_succ']
  apply Filter.EventuallyEq.iteratedDeriv_eq
  have ht : Tendsto (fun t => (z.1 * Real.exp t,z.2)) (𝓝 (0:ℝ)) (𝓝 z) := by
    simpa using (show ContinuousAt (fun t => (z.1 * Real.exp t,z.2)) 0 by fun_prop).tendsto
  filter_upwards [ht.eventually (hf.eventually (by simp))] with t ht
  have hm := ((Real.hasDerivAt_exp t).const_mul z.1).prodMk (hasDerivAt_const t z.2)
  exact ((ht.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hm).deriv

lemma fastAt_succ (hf : ContDiffAt ℝ 1 F z) (k : ℕ) :
    fastAt (k+1) F z = fastAt k (stepD .fast .line F) z := by
  unfold fastAt
  rw [iteratedDeriv_succ']
  apply Filter.EventuallyEq.iteratedDeriv_eq
  have ht : Tendsto (fun t => (z.1,z.2.1,t)) (𝓝 z.2.2) (𝓝 z) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  filter_upwards [ht.eventually (hf.eventually (by simp))] with t ht
  have hm := (hasDerivAt_const t z.1).prodMk
    ((hasDerivAt_const t z.2.1).prodMk (hasDerivAt_id' t))
  exact ((ht.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hm).deriv

lemma logAt_smooth (hf : ContDiffAt ℝ ∞ F z) (i : ℕ) :
    ContDiffAt ℝ ∞ (logAt i F) z := by
  induction i generalizing F with
  | zero => simpa [show logAt 0 F = F by ext; simp [logAt,logD]]
  | succ i ih =>
    refine (ih (step_smooth hf .fast .scale)).congr_of_eventuallyEq ?_
    filter_upwards [(hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)] with x hx
    exact logAt_succ .fast hx i

lemma fastAt_smooth (hf : ContDiffAt ℝ ∞ F z) (k : ℕ) :
    ContDiffAt ℝ ∞ (fastAt k F) z := by
  induction k generalizing F with
  | zero => simpa [show fastAt 0 F = F by ext; simp [fastAt]]
  | succ k ih =>
    refine (ih (step_smooth hf .fast .line)).congr_of_eventuallyEq ?_
    filter_upwards [(hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)] with x hx
    exact fastAt_succ hx k

lemma Run.logAt (hf : Run d m w (n+i) F) : Run d m w n (RefBuild.logAt i F) := by
  induction i generalizing F with
  | zero => rwa [show RefBuild.logAt 0 F = F by ext; simp [RefBuild.logAt,logD]]
  | succ i ih =>
    refine (ih (hf.step .scale)).congr ?_
    filter_upwards [hf.reg] with h hr y hy s hs
    filter_upwards [((hr _ hy _ hs).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)]
      with z hz
    exact (logAt_succ m hz i).symm

lemma Run.fastAt (hf : Run d .fast w (n+k) F) : Run d .fast w n (RefBuild.fastAt k F) := by
  induction k generalizing F with
  | zero => rwa [show RefBuild.fastAt 0 F = F by ext; simp [RefBuild.fastAt]]
  | succ k ih =>
    refine (ih (hf.step .line)).congr ?_
    filter_upwards [hf.reg] with h hr y hy s hs
    filter_upwards [((hr _ hy _ hs).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)]
      with z hz
    exact (fastAt_succ hz k).symm


lemma Run.transfer (hf : Run d m w j F) (hd : Geometry d)
    (hg : OnTrace d m fun z => ContDiffAt ℝ ∞ (sectionAt G z.1 z.2.2) z.2.1)
    (he : OnTrace d m fun z => G z = F z) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s, valid d m h s → ∀ y ∈ d.surface,
      covNorm d (sectionAt G h s) j y ≤ C * |w h s| := by
  obtain ⟨C,hC,hb⟩ := hf.norm hd
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,hg,he,hf.reg] with h hb hg he hf s hs y hy
  have hG : Smooth d.surface (sectionAt G h s) := fun _ hz => hg _ hz _ hs
  have hF : Smooth d.surface (sectionAt F h s) := fun _ hz => section_smooth (hf _ hz _ hs)
  rw [surface_norm hd hG hF (fun _ hz => he _ hz _ hs) hy]
  exact hb _ hs y hy

def overPoint (F : TraceFn N) (y : E N) := fun p : ℝ × ℝ => F (p.1,y,p.2)

lemma fast_log_congr (he : overPoint G y =ᶠ[𝓝 (h,s)] overPoint F y) (i k : ℕ) :
    fastAt k (logAt i G) (h,y,s) = fastAt k (logAt i F) (h,y,s) := by
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [(continuousAt_const.prodMk_nhds continuousAt_id).eventually
    he.eventuallyEq_nhds] with t ht
  exact log_congr (ht.comp_tendsto (continuousAt_id.prodMk_nhds continuousAt_const)) i

lemma Run.expansion (hf : Run d .fast w (j+k+i) F) (hd : Geometry d)
    (hg : TraceReg d .fast G)
    (he : OnTrace d .fast fun z =>
      overPoint G z.2.1 =ᶠ[𝓝 (z.1,z.2.2)] overPoint F z.2.1) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s, valid d .fast h s → ∀ y ∈ d.surface,
      covNorm d (sectionAt (RefBuild.fastAt k (RefBuild.logAt i G)) h s) j y ≤
        C * |w h s| := by
  refine hf.logAt.fastAt.transfer hd ?_ ?_
  · filter_upwards [hg] with h hg y hy s hs
    exact section_smooth (fastAt_smooth (logAt_smooth (hg y hy s hs) _) _)
  filter_upwards [he] with h he y hy s hs
  exact fast_log_congr (he _ hy _ hs) i k

def freeze (F : TraceFn N) (s : ℝ) (z : Coord N) := F (z.1,z.2.1,s)

lemma Run.composite (hf : Run d (.trace σ) w (j+i) F) (hd : Geometry d)
    (hg : OnTrace d (.trace σ) fun z => ContDiffAt ℝ ∞ (freeze G z.2.2) z)
    (he : OnTrace d (.trace σ) fun z => (fun a => G (a,z.2)) =ᶠ[𝓝 z.1] fun a => F (a,z.2)) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r, valid d (.trace σ) h r → ∀ y ∈ d.surface,
      covNorm d (sectionAt (RefBuild.logAt i G) h r) j y ≤ C * |w h r| := by
  refine hf.logAt.transfer hd ?_ ?_
  · filter_upwards [hg] with h hg y hy r hr
    exact section_smooth (F := RefBuild.logAt i (freeze G r)) (logAt_smooth (hg y hy r hr) i)
  filter_upwards [he] with h he y hy r hr
  exact log_congr (he _ hy _ hr) i

end Corner.RefBuild
