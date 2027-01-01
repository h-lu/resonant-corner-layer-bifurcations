module
public import Resonant.Reference.Phase
public import Resonant.Reference.OuterBounds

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
variable {L : ℝ} {f g : Family N}
open Outside Physical
variable {η χ : Line} {T : Collar d} {z n' : E N}

def amplitude (d : Data N) (η χ : Line) (x : E N) :=
  -χ (depth d x) * flux (rate d) (phase d η) d.m (foot d x)

lemma amplitude_at (hd : Geometry d) (hc : Cut χ b) (hx : x ∈ frontier d.Ω) (η : Line) :
    amplitude d η χ x = -flux (rate d) (phase d η) d.m x := by
  have ht := coords_base hd hx
  rw [amplitude,show depth d x = 0 from congrArg Prod.snd ht,
    show foot d x = x from congrArg Prod.fst ht,hc.2.2.1.self_of_nhds,neg_one_mul]

lemma Wall.amplitude_zero (hw : Wall d a) (hd : Geometry d)
    (hc : Cut χ b) (hb : b < a) (hx : b ≤ bdryDist d x) (η : Line) :
    amplitude d η χ =ᶠ[𝓝 x] 0 := by
  rcases hx.eq_or_lt with he|he
  · have hn : depth d x ∉ tsupport χ := fun h => by
      have hh := abs_lt.mpr (hc.2.2.2 h)
      exact hh.ne ((foot_ray hd x).2.trans he.symm)
    have hu : ContDiffAt ℝ ∞ (depth d) x := (hw.regular hd (he ▸ hb)).1.snd
    filter_upwards [hu.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp hn)] with y hy
    simp [amplitude,show χ (depth d y) = 0 from hy]
  filter_upwards [(continuous_infDist_pt (frontier d.Ω)).continuousAt.eventually
    (lt_mem_nhds he)] with y hy
  rw [amplitude,cut_off hc ((le_of_lt hy).trans (foot_ray hd y).2.ge),
    neg_zero,zero_mul,Pi.zero_apply]

lemma Wall.amplitude_reg (hw : Wall d a) (hd : Geometry d)
    (hη : Gate η b c) (hc : c < a) (hh : Cut χ b) : Smooth (off d) (amplitude d η χ) := by
  intro x _
  rcases lt_or_ge (bdryDist d x) b with hx|hx
  · have hv := hw.regular hd (hx.trans (hη.tight.trans hc))
    have hf := flux_reg (rate_pos hd) (hw.phase_regular hd hη hc) (smooth_m hd)
    exact (hh.2.1.contDiffAt.comp (f := depth d) x hv.1.snd).neg.mul
      ((hf _ (wall_off hd (foot_info hd x).1)).comp (f := foot d) x hv.1.fst)
  exact contDiffAt_const.congr_of_eventuallyEq
    (hw.amplitude_zero hd hh (hη.tight.trans hc) hx η)

lemma Wall.lead_term (hw : Wall d a) (hd : Geometry d) (hη : Gate η b c)
    (hc : c < a) (hh : Cut χ b) (hz : z ∈ frontier d.Ω) (hn : Outward d.Ω z n')
    (hs : s ∈ Ico 0 b) (h : ℝ) :
    headTerm (amplitude d η χ) (phase d η) h (z-s • n') =
      -eps h * χ s * (fderiv ℝ d.m z n' / rate d z) *
        Real.exp (-(rate d (z-s • n')*s / eps h)) := by
  let x := z-s • n'
  have he : x = ray d z s := by unfold x; rw [ray,inward_eq hd hz hn,smul_neg,sub_eq_add_neg]
  have ht : |s| < b := (abs_of_nonneg hs.1).trans_lt hs.2
  have hu : coords d x = (z,s) := he ▸ (hw.local_data _ hz s (ht.trans (hη.tight.trans hc))).1
  have hr : depth d x = s := congrArg Prod.snd hu
  have hd' : bdryDist d x < b := by rw [← (foot_ray hd x).2,hr]; exact ht
  have hp := (rate_pos hd).2 _ (wall_off hd hz)
  have hf : flux (rate d) (phase d η) d.m z = fderiv ℝ d.m z n' / rate d z := by
    rw [flux,hw.phase_gradient hd hη hh.1 hz hn,map_smul,smul_eq_mul]
    field_simp
  change headTerm _ _ _ x = _
  rw [headTerm,amplitude,hr,show foot d x = z from congrArg Prod.fst hu,hf,
    (phase_eq hd hη hd').eq_of_nhds,Pi.mul_apply,hr]
  unfold x
  ring

lemma Wall.outer (hw : Wall d a) (hd : Geometry d)
    (hη : Gate η b c) (hc : c < a) (hh : Cut χ b) :
    ∃ W, Outer (off d) (rate d) (phase d η) (defect d η) d.m (amplitude d η χ) W ∧
      ∀ l : ℕ, ∀ h > 0, Neumann d (outside d.m (rate d) (phase d η) W l h) := by
  have hp := hw.make_phase hd hη hh.1 hc
  obtain ⟨W,hW⟩ := outer_series hp.mass hp.scale hp.defect (smooth_m hd)
    (hw.amplitude_reg hd hη hc hh)
  refine ⟨W,hW,fun l _ ht x hx n hn => ?_⟩
  exact hW.normal (smooth_m hd) hp.scale hp.mass (wall_off hd hx) (phase_wall hd hη hh.1 hx)
    (hw.phase_gradient hd hη hh.1 hx hn) (normal_length hd hx hn) (amplitude_at hd hh hx _) l ht

end Corner.RefBuild
