module
public import Resonant.Slow.Sampling

@[expose] public noncomputable section
namespace Corner.Slow
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
open Physical Outside NormalODE RefBuild
variable {N : ℕ} {d : Data N} {D K O S : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {T : Collar d} {i k n j : ℕ} {m : ℤ}
  {W Y : Coeff N} {F G Z₀ : E N → Line} {M : Annulus.Frame d D ρ}

lemma compact_rapid (ho : IsOpen O) (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) :
    Schwartz O (fun _ => χ) := by
  obtain ⟨C,hC⟩ := (show IsCompact (tsupport χ) from hs).exists_bound_of_continuousOn
    (continuousOn_id (s := tsupport χ))
  intro m σ hσ
  refine (NormalODE.Symbol.zero O σ m).agree ho hσ
    (fun _ _ _ => hc.contDiffAt.comp _ contDiffAt_snd) ?_
  filter_upwards [eventually_gt_atTop C,eventually_gt_atTop (0:ℝ)] with t ht hp x _
  by_contra he
  have he' : χ (σ*t) ≠ 0 := Ne.symm he
  have hh := hC _ (subset_tsupport _ he')
  rw [id_eq,Real.norm_eq_abs,abs_mul,Side.abs hσ,one_mul,abs_of_pos hp] at hh
  exact ht.not_ge hh

def scaleAt (T : Collar d) (x : E N) := Zoom.root d (T.π x)

lemma scale_good (hd : Geometry d) (T : Collar d) :
    Positive (region T) (scaleAt T) := by
  constructor
  · intro x hx
    exact ((Zoom.kappa_around hd (foot_mem hx)).self_of_nhds.2).comp x (T.local_info _ hx).2.2.1
  exact fun _ hx => Real.rpow_pos_of_pos (hd.positive _ (foot_mem hx)) _

def input (M : Annulus.Frame d D ρ) (T : Collar d) (χ : Line) :=
  NormalODE.coeff M.gate * stretch (fun _ => χ) (scaleAt T)

lemma input_rapid (hd : Geometry d) (M : Annulus.Frame d D ρ) (T : Collar d)
    (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) :
    Rapid (region T) (Locality.strip d D M.outer) (input M T χ) := by
  constructor
  · intro m
    exact ((compact_rapid (region_open T) hc hs m).dilate (region_open T)
      (scale_good hd T)).by_coeff (fun _ _ => M.inner.reg.contDiffAt) (region_open T)
  intro x hx
  ext s
  simp only [input,Pi.mul_apply,NormalODE.coeff,(M.inner.off hx).eq_of_nhds,Pi.zero_apply,zero_mul]

lemma read_input (hl : Label d D) (M : Annulus.Frame d D ρ) (T : Collar d) (χ : Line) (h : ℝ) :
    sample T.ρ h (input M T χ) = M.second χ h := by
  funext x
  simp only [input,sample,Pi.mul_apply,NormalODE.coeff,stretch,scaleAt,
    Annulus.Frame.second,Annulus.rescale]
  by_cases hx : x ∈ Locality.strip d D M.outer
  · obtain ⟨y,hy,t,ht,rfl⟩ := hx
    have he := T.inverse _ (hl.1 hy) _ ((abs_le.mpr ht).trans_lt (M.inner.stop.trans T.radius))
    have hm := (Annulus.read_coord hl M.outerCut M.tube hy (abs_le.mpr ht)).1
    rw [he.1,he.2,Annulus.Frame.phase,hm,mul_div_assoc]
    rfl
  rw [(M.inner.off hx).eq_of_nhds]
  simp

lemma surface_input (hd : Geometry d) (hl : Label d D) (M : Annulus.Frame d D ρ)
    (T : Collar d) (hc : ContDiff ℝ ∞ χ) (hy : y ∈ D) :
    rd (input M T χ) 2 y =
      fun s => (Zoom.root d y)^2 * iteratedDeriv 2 χ (Zoom.root d y*s) := by
  have h := T.base hd (hl.1 hy)
  have he : M.gate y = 1 := M.inner.on _ ⟨y,hy,0,abs_le.mp (by simpa using M.inner.start.le),
    by simp [Data.atR]⟩
  have hχ : ContDiff ℝ 2 χ := hc.of_le (by simp)
  have hi : input M T χ y = fun s => χ (Zoom.root d y*s) := by
    funext s
    simp only [input,Pi.mul_apply,NormalODE.coeff,stretch,scaleAt,h.2,he,one_mul]
  ext s
  rw [rd,hi,iteratedDeriv_comp_const_mul hχ]


lemma surface_solve (hd : Geometry d) (hl : Label d D) (M : Annulus.Frame d D ρ)
    (hw : RefBuild.Tube v d D T W) (hc : ContDiff ℝ ∞ χ)
    (hf : ShiftedSolve v.lower (iteratedDeriv 2 χ) w 0) (hy : y ∈ D) :
    ShiftedSolve (W 0 y) (rd (input M T χ) 2 y) (push (Zoom.root d y) w) 0 := by
  have hp : 0 < Zoom.root d y := Real.rpow_pos_of_pos (hd.positive _ (hl.1 hy)) _
  have he : W 0 y = scaled v.lower (Zoom.root d y) := by
    rw [Inner.lead hw,branch,cubeScale,ratio_at hd T (hl.1 hy),
        ite_eq_left (show y ∈ T.π ⁻¹' D by simpa only [mem_preimage,(T.base hd (hl.1 hy)).2] using hy)]
    rfl
  rw [he]
  apply solve_push hp
  have hi : pull (Zoom.root d y) (rd (input M T χ) 2 y) = iteratedDeriv 2 χ := by
    ext s
    simp only [pull,surface_input hd hl M T hc hy,mul_inv_cancel_left₀ hp.ne',
      inv_mul_cancel_left₀ (pow_ne_zero _ hp.ne')]
  rwa [hi,zero_div]


end Corner.Slow
