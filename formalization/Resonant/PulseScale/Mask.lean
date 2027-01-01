module
public import Resonant.PulseScale.Shift

@[expose] public noncomputable section
namespace Corner.PulseScale
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open  RefBuild NormalODE
variable {N i j k n l : ℕ} {d : Data N} {x y z : E N} {v : Normal}
  {D E' K O S : Set (E N)} {p q ρ φ : Field N} {A B W : Coeff N}
  {U V F : Family N} {h t a b s r : ℝ} {χ χb : Line}
  {Y Z : E N → Line}
variable {f g u w : Family N} {o : Option (Fin N)} {c C : ℝ} {m : ℤ}
open Outside Physical PulseBase
variable {T : Collar d} {L : Layout d}

def mask (T : Collar d) (χ : Line) := scan (1/2) T.ρ (fun _ => χ)

lemma gate_symbol (hχ : Gate χ 2 3) (ho : IsOpen O) (m : ℤ) :
    NormalODE.Symbol O 1 m (fun _ => χ) := by
  apply (NormalODE.Symbol.zero O 1 m).agree ho (Or.inr rfl)
  · exact fun x _ s => hχ.reg.contDiffAt.comp (f := Prod.snd) (x,s) contDiffAt_snd
  filter_upwards [eventually_gt_atTop (3:ℝ)] with t ht x _
  simp [hχ.out t (ht.le.trans (le_abs_self t))]

lemma Zone.mask (hz : Zone T K) (hχ : Gate χ 2 3) (a : ℝ) :
    Slow K T.ρ a (PulseScale.mask T χ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*a)
  have he := scan_slow (region_open T) hz.inside hz.compact (coord_smooth T)
    (by norm_num : 0 < (1/2:ℝ)) hz.sign (gate_symbol hχ (region_open T) (-(n:ℤ)))
  exact he.lower (by push_cast; linarith)

lemma Zone.outer (hz : Zone T K) (hχ : Gate χ 2 3) :
    Slow K T.ρ 0 (1 - PulseScale.mask T χ) :=
  (of_est (const_est K 0 1)).sub (hz.mask hχ 0) hz.size

lemma mask_core (hχ : Gate χ 2 3) (hh : 0 < h) (hx : x ∈ region T)
    (he : |T.ρ x| ≤ Real.sqrt h) :
    joint (mask T χ) =ᶠ[𝓝 (h,x)] fun _ => 1 := by
  have hc : ContinuousAt (fun z : ℝ × E N => T.ρ z.2 / z.1^((1:ℝ)/2)) (h,x) :=
    ((coord_smooth T x hx).continuousAt.comp continuousAt_snd).div
      (continuousAt_fst.rpow_const (Or.inl hh.ne')) (Real.rpow_pos_of_pos hh _).ne'
  have hs : |T.ρ x / h^((1:ℝ)/2)| < 2 := by
    rw [abs_div,← Real.sqrt_eq_rpow,abs_of_pos (Real.sqrt_pos.2 hh)]
    exact lt_of_le_of_lt ((div_le_one (Real.sqrt_pos.2 hh)).mpr he) (by norm_num)
  exact (hc.abs.eventually (gt_mem_nhds hs)).mono fun _ hv => hχ.on _ (le_of_lt hv)

lemma linear_part (d : Data N) (U : Family N) :
    denom d + defect d U = (fun h x => 2*(U h x - d.p x)) := by
  ext
  simp [denom,defect,shift,fixed]
  ring


end Corner.PulseScale
