module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

section
namespace ToralFSN

/-- Determinant in (4.3), before solving the three fixed-point equations. -/
theorem foldDet (a d e j β : ℝ) :
    (!![0, 1, 0; -a, d, e; 0, j, β]).det = a * β := by
  simp [Matrix.det_fin_three]

end ToralFSN
end

section
open Set Filter Topology
open scoped ContDiff
namespace ToralFSN

variable {E V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Smoothness throughout one neighborhood, not just germs of each finite order. -/
def SmoothNear (fn : E → V) (base : E) : Prop :=
  ∀ᶠ pt in 𝓝 base, ContDiffAt ℝ ∞ fn pt

theorem SmoothNear.atBase {fn : E → V} {base : E} (hs : SmoothNear fn base) :
    ContDiffAt ℝ ∞ fn base := hs.self_of_nhds

theorem SmoothNear.comp {fn : E → V} {gn : V → W} {base : E}
    (hg : SmoothNear gn (fn base)) (hf : SmoothNear fn base) :
    SmoothNear (fun pt => gn (fn pt)) base := by
  filter_upwards [hf, hf.atBase.continuousAt.eventually hg] with pt hp hq
  exact hq.comp pt hp

theorem invertible_of_ker [FiniteDimensional ℝ V] (op : V →L[ℝ] V)
    (hker : ∀ vec, op vec = 0 → vec = 0) : op.IsInvertible := by
  have hzero : LinearMap.ker op.toLinearMap = ⊥ := LinearMap.ker_eq_bot'.mpr hker
  have hfull : LinearMap.range op.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hzero))
  exact ⟨ContinuousLinearEquiv.ofBijective op hzero hfull, rfl⟩

theorem invertible_scalar {op : ℝ →L[ℝ] ℝ} (hn : op 1 ≠ 0) : op.IsInvertible := by
  apply invertible_of_ker
  intro val hv
  have h : val * op 1 = 0 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, hv]
  exact (mul_eq_zero.mp h).resolve_right hn

variable [CompleteSpace E] [CompleteSpace V]

/-- Local zero set, including uniqueness in a joint neighborhood and a smooth selector. -/
structure ZeroGraph (fn : E × V → V) (base : E × V) (branch : E → V) : Prop where
  initial : branch base.1 = base.2
  smooth : SmoothNear branch base.1
  solves : ∀ᶠ par in 𝓝 base.1, fn (par, branch par) = 0
  unique : ∀ᶠ pt in 𝓝 base, fn pt = 0 ↔ branch pt.1 = pt.2

theorem implicit_near {fn : E × V → V} {base : E × V}
    (hs : SmoothNear fn base) (hz : fn base = 0)
    (hi : (fderiv ℝ fn base ∘L ContinuousLinearMap.inr ℝ E V).IsInvertible) :
    ∃ branch, ZeroGraph fn base branch := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let branch := hs.atBase.implicitFunction hn hi
  have init : branch base.1 = base.2 := hs.atBase.implicitFunction_apply_self hn hi
  have sol : ∀ᶠ par in 𝓝 base.1, fn (par, branch par) = 0 := by
    simpa only [hz] using hs.atBase.eventually_apply_implicitFunction hn hi
  have unq : ∀ᶠ pt in 𝓝 base, fn pt = 0 ↔ branch pt.1 = pt.2 := by
    simpa only [hz] using hs.atBase.eventually_apply_eq_iff_implicitFunction hn hi
  refine ⟨branch, init, ?_, sol, unq⟩
  have hpair : Tendsto (fun par => (par, branch par)) (𝓝 base.1) (𝓝 base) := by
    have hc : ContinuousAt branch base.1 := (hs.atBase.contDiffAt_implicitFunction hn hi).continuousAt
    simpa only [init, id_eq, Prod.mk.eta] using (continuousAt_id.prodMk hc).tendsto
  have hd : ContinuousAt (fun pt => fderiv ℝ fn pt ∘L ContinuousLinearMap.inr ℝ E V) base :=
    (hs.atBase.continuousAt_fderiv hn).clm_comp continuousAt_const
  filter_upwards [sol, hpair.eventually hs, hpair.eventually unq.eventually_nhds,
    hpair.eventually (hd.eventually hi.eventually_nhds)] with par hp hsp hu hip
  let loc := hsp.implicitFunction hn hip
  have hloc : ContDiffAt ℝ ∞ loc par := hsp.contDiffAt_implicitFunction hn hip
  have hl : loc par = branch par := hsp.implicitFunction_apply_self hn hip
  have hg : Tendsto (fun val => (val, loc val)) (𝓝 par) (𝓝 (par, branch par)) := by
    simpa only [hl, id_eq] using (continuousAt_id.prodMk hloc.continuousAt).tendsto
  apply hloc.congr_of_eventuallyEq
  filter_upwards [hg.eventually hu, hsp.eventually_apply_implicitFunction hn hip] with val huv hv
  exact huv.mp (hv.trans hp)

end ToralFSN
end

section
open Set Filter Topology
open scoped ContDiff
namespace ToralFSN

/-- The control parameter and the singular parameter, in that order. -/
abbrev Params := ℝ × ℝ

/-- The local return section in normalized coordinates (x,y,z). -/
abbrev Sect := ℝ × ℝ × ℝ

/-- The map in (4.1) with the two slow displacements multiplied by ε. -/
def step (K : Params × Sect → Sect) (par : Params) (pt : Sect) : Sect :=
  (pt.1 + (K (par, pt)).1, pt.2.1 + par.2 * (K (par, pt)).2.1,
    pt.2.2 + par.2 * (K (par, pt)).2.2)

theorem fixed_iff {K : Params × Sect → Sect} {par : Params} {pt : Sect} (hp : par.2 ≠ 0) :
    step K par pt = pt ↔ K (par, pt) = 0 := by
  simp [step, Prod.ext_iff, hp]

/-- Linearization of the divided displacement (4.3), acting on a section vector. -/
def action (a d e j β : ℝ) (vec : Sect) : Sect :=
  (vec.2.1, -a * vec.1 + d * vec.2.1 + e * vec.2.2, j * vec.2.1 + β * vec.2.2)

structure SectionJet (K : Params × Sect → Sect) (a d e j β : ℝ) : Prop where
  smooth : SmoothNear K 0
  zero : K 0 = 0
  linear : ∀ vec, fderiv ℝ K 0 (0, vec) = action a d e j β vec
  fast : a ≠ 0
  weak : β ≠ 0

variable {K : Params × Sect → Sect} {a d e j β : ℝ}

theorem SectionJet.invertible (jet : SectionJet K a d e j β) :
    (fderiv ℝ K 0 ∘L ContinuousLinearMap.inr ℝ Params Sect).IsInvertible := by
  apply invertible_of_ker
  rintro ⟨xx, yy, zz⟩ heq
  change fderiv ℝ K 0 (0, (xx, yy, zz)) = 0 at heq
  rw [jet.linear] at heq
  simp only [action, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at heq
  obtain ⟨rfl, hx, hz⟩ := heq
  have hz' : zz = 0 := by simpa [jet.weak] using hz
  subst zz
  have hx' : xx = 0 := by simpa [jet.fast] using hx
  subst xx
  rfl

theorem SectionJet.branch (jet : SectionJet K a d e j β) :
    ∃ branch, ZeroGraph K 0 branch ∧
      (∀ᶠ par in 𝓝 (0 : Params), step K par (branch par) = branch par) ∧
      (∀ᶠ pair in 𝓝 (0 : Params × Sect), 0 < pair.1.2 →
        (step K pair.1 pair.2 = pair.2 ↔ branch pair.1 = pair.2)) := by
  obtain ⟨branch, hg⟩ := implicit_near jet.smooth jet.zero jet.invertible
  refine ⟨branch, hg, ?_, ?_⟩
  · filter_upwards [hg.solves] with par hp
    simp [step, hp]
  · filter_upwards [hg.unique] with pair hp hpos
    exact (fixed_iff hpos.ne').trans hp

end ToralFSN
end

section
open Set
namespace ToralFSN.Isolation

theorem chooseSign (val : ℝ) : ∃ sign : ℝ, |sign| = 1 ∧ sign * val = |val| := by
  rcases le_total 0 val with hn | hn
  · exact ⟨1, by simp, by simp [abs_of_nonneg hn]⟩
  · exact ⟨-1, by simp, by simp [abs_of_nonpos hn]⟩

theorem signed {sign val bound : ℝ} (hs : |sign| = 1) (hv : |val| ≤ bound) :
    -bound ≤ sign * val ∧ sign * val ≤ bound :=
  abs_le.mp (by simpa only [abs_mul, hs, one_mul] using hv : |sign * val| ≤ bound)

variable {Space : Type*} [TopologicalSpace Space] {points : Set Space}
  {next : Space → Space} {xx yy zz : Space → ℝ}

theorem tilt (hc : IsCompact points) (hne : points.Nonempty) (hf : MapsTo next points points)
    (hx : ContinuousOn xx points) (hy : ContinuousOn yy points)
    {size tol : ℝ} (hp : 0 < tol)
    (hsize : ∀ pt ∈ points, |xx pt| ≤ size)
    (hfast : ∀ pt ∈ points, |xx (next pt) - xx pt - yy pt| ≤ tol * size)
    (hslow : ∀ pt ∈ points, |yy (next pt) - yy pt| ≤ tol ^ 2 * size) :
    ∀ pt ∈ points, |yy pt| ≤ 4 * tol * size := by
  intro pt hpt
  obtain ⟨sign, hs, heq⟩ := chooseSign (yy pt)
  let test := fun val => sign * yy val + tol * (sign * xx val)
  have htest : ContinuousOn test points :=
    (continuousOn_const.mul hy).add (continuousOn_const.mul (continuousOn_const.mul hx))
  obtain ⟨peak, hm, hmax⟩ := hc.exists_isMaxOn hne htest
  have hstep := isMaxOn_iff.mp hmax (next peak) (hf hm)
  have hpt' := isMaxOn_iff.mp hmax pt hpt
  dsimp only [test] at hstep hpt'
  have hbound : sign * yy peak ≤ 2 * tol * size := by
    by_contra! hlarge
    have hd := (signed hs (hfast peak hm)).1
    have he := (signed hs (hslow peak hm)).1
    have hinc : tol * size < sign * xx (next peak) - sign * xx peak := by
      linarith only [hd, hlarge]
    linarith only [hstep, he, mul_lt_mul_of_pos_left hinc hp]
  have h1 := mul_le_mul_of_nonneg_left (signed hs (hsize peak hm)).2 hp.le
  have h2 := mul_le_mul_of_nonneg_left (signed hs (hsize pt hpt)).1 hp.le
  rw [← heq]
  linarith only [hpt', hbound, h1, h2]

theorem weakBound (hc : IsCompact points) (hne : points.Nonempty)
    (hf : MapsTo next points points) (hb : SurjOn next points points)
    (hz : ContinuousOn zz points) {eps β radius : ℝ} (he : 0 < eps)
    (hn : β ≠ 0) (hs : 0 ≤ 1 + eps * β)
    (hstep : ∀ pt ∈ points, |zz (next pt) - (1 + eps * β) * zz pt| ≤ eps * |β| * radius) :
    ∀ pt ∈ points, |zz pt| ≤ radius := by
  obtain ⟨peak, hpeak, hmax⟩ := hc.exists_isMaxOn hne hz.abs
  suffices |zz peak| ≤ radius from fun pt hp => (isMaxOn_iff.mp hmax pt hp).trans this
  have hmod (pt) (hp : pt ∈ points) :
      abs (|zz (next pt)| - (1 + eps * β) * |zz pt|) ≤ eps * |β| * radius := by
    simpa only [abs_mul, abs_of_nonneg hs] using
      (abs_abs_sub_abs_le _ _).trans (hstep pt hp)
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · obtain ⟨prev, hprev, eprev⟩ := hb hpeak
    have hmax' : |zz prev| ≤ |zz peak| := isMaxOn_iff.mp hmax prev hprev
    have hineq := (abs_le.mp (hmod prev hprev)).2
    rw [eprev, abs_of_neg hneg] at hineq
    apply le_of_mul_le_mul_left _ (mul_pos he (neg_pos.mpr hneg))
    linarith only [hineq, mul_le_mul_of_nonneg_left hmax' hs]
  · have hmax' : |zz (next peak)| ≤ |zz peak| := isMaxOn_iff.mp hmax _ (hf hpeak)
    have hineq := (abs_le.mp (hmod peak hpeak)).1
    rw [abs_of_pos hpos] at hineq
    apply le_of_mul_le_mul_left _ (mul_pos he hpos)
    linarith only [hmax', hineq]

omit [TopologicalSpace Space] in
theorem fastPeak {peak : Space} (hp : peak ∈ points) (hf : MapsTo next points points)
    (hb : SurjOn next points points) {size tol eps force cost : ℝ}
    (hsize : ∀ pt ∈ points, |xx pt| ≤ size) (hpeak : |xx peak| = size)
    (hm : 0 < size) (ht' : 5 * tol < 1 / 2)
    (he : 0 < eps) (ha : 0 < force) (hc : cost * tol < force / 4)
    (hsmall : ∀ pt ∈ points, |xx (next pt) - xx pt| ≤ 5 * tol * size)
    (hdrive : ∀ pt ∈ points, |yy (next pt) - yy pt - eps * (force * xx pt)| ≤
      eps * (force / 4 * size))
    (hsecond : ∀ pt ∈ points,
      |(xx (next (next pt)) - xx (next pt)) - (xx (next pt) - xx pt) -
        (yy (next pt) - yy pt)| ≤ tol * (|xx (next pt) - xx pt| + eps * cost * size)) : False := by
  obtain ⟨prev, hprev, hstep⟩ := hb hp
  obtain ⟨sign, hs, hsign⟩ := chooseSign (xx peak)
  rw [hpeak] at hsign
  have hpv := (signed hs (hsize prev hprev)).2
  have hn := (signed hs (hsize (next peak) (hf hp))).2
  have hdelta := hsmall prev hprev
  rw [hstep] at hdelta
  have hclose : size / 2 < sign * xx prev := by
    linarith only [hsign, (signed hs hdelta).2, mul_lt_mul_of_pos_right ht' hm]
  have hslope : |xx peak - xx prev| = sign * (xx peak - xx prev) := by
    have hnn : 0 ≤ sign * (xx peak - xx prev) := by linarith only [hsign, hpv]
    exact (show |xx peak - xx prev| = |sign * (xx peak - xx prev)| by rw [abs_mul, hs, one_mul]).trans
      (abs_of_nonneg hnn)
  have hfirst := (signed hs (hdrive prev hprev)).1
  have hlast := (signed hs (hsecond prev hprev)).1
  rw [hstep] at hfirst
  rw [hstep, hslope] at hlast
  have hinc : eps * (force / 4 * size) < sign * (yy peak - yy prev) := by
    linarith only [hfirst, mul_lt_mul_of_pos_left hclose (mul_pos he ha)]
  have hnonneg := mul_nonneg (show 0 ≤ 1 - tol by linarith only [ht'])
    (show 0 ≤ sign * (xx peak - xx prev) by linarith only [hsign, hpv])
  linarith only [hinc, hnonneg, hlast, hn, hsign, mul_lt_mul_of_pos_left hc (mul_pos he hm)]

end ToralFSN.Isolation
end

section
open Filter Topology Set
open scoped ContDiff
namespace ToralFSN
namespace Isolation

variable {K : Params × Sect → Sect} {a d e j β cost width tol : ℝ}

structure Scales (a d e j β cost width tol : ℝ) : Prop where
  pos : 0 < tol
  small : 5 * tol < 1 / 2
  relative : 4 * tol < width
  narrow : width < 1
  drive : tol + |d| * (4 * tol) + |e| * width < -a / 4
  weak : tol + |j| * (4 * tol) < |β| * width
  second : cost * tol < -a / 4

private theorem thresholds (ha : a < 0) (hb : β ≠ 0) (d e j cost : ℝ) :
    ∃ width tol, Scales a d e j β cost width tol := by
  have nearby : ∀ᶠ val in 𝓝[>] (0 : ℝ), val < 1 ∧ |e| * val < -a / 4 := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    exact (gt_mem_nhds (by norm_num : (0 : ℝ) < 1) : ∀ᶠ val in 𝓝 (0 : ℝ), val < 1).and
      ((continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by simp; linarith))
  have hpos : ∀ᶠ val in 𝓝[>] (0 : ℝ), 0 < val := self_mem_nhdsWithin
  obtain ⟨width, hwpos, hw, hd⟩ := (hpos.and nearby).exists
  have choose (coeff bound : ℝ) (hp : 0 < bound) :
      ∀ᶠ val in 𝓝[>] (0 : ℝ), coeff * val < bound :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      ((continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by simpa))
  have hab : 0 < -a / 4 := by linarith
  obtain ⟨tol, ht, h1, h2, h3, h4, h5⟩ := (hpos.and ((choose 5 (1/2) (by norm_num)).and
    ((choose 4 width hwpos).and ((choose (1 + 4 * |d|) (-a / 4 - |e| * width) (sub_pos.mpr hd)).and
    ((choose (1 + 4 * |j|) (|β| * width) (mul_pos (abs_pos.mpr hb) hwpos)).and
    (choose cost _ hab)))))).exists
  exact ⟨width, tol, ht, h1, h2, hw, by linarith only [h3], by linarith only [h4], h5⟩

private theorem components {vec : Sect} {bound : ℝ} :
    ‖vec‖ ≤ bound ↔ |vec.1| ≤ bound ∧ |vec.2.1| ≤ bound ∧ |vec.2.2| ≤ bound := by
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]

private theorem isolate (sc : Scales a d e j β cost width tol) (ha : a < 0) (hb : β ≠ 0)
    {par : Params} (he : 0 < par.2) (he' : par.2 * cost < tol ^ 2)
    (hweak : 0 ≤ 1 + par.2 * β) {base : Sect} (hz : K (par, base) = 0)
    {points : Set Sect} (hc : IsCompact points) (hne : points.Nonempty)
    (hf : MapsTo (step K par) points points) (hr : SurjOn (step K par) points points)
    (hdata : ∀ pt ∈ points, ∀ other ∈ insert base points,
      ‖K (par, pt) - K (par, other) - action a d e j β (pt - other)‖ ≤ tol * ‖pt - other‖ ∧
      ‖K (par, pt) - K (par, other)‖ ≤ cost * ‖pt - other‖)
    (hcost : 0 < cost) : points = {base} := by
  let xx := fun (pt : Sect) => pt.1 - base.1
  let yy := fun (pt : Sect) => pt.2.1 - base.2.1
  let zz := fun (pt : Sect) => pt.2.2 - base.2.2
  obtain ⟨peak, hpeak, hmax⟩ := hc.exists_isMaxOn hne
    (show ContinuousOn (fun pt => ‖pt - base‖) points by fun_prop)
  let size := ‖peak - base‖
  have bound : ∀ pt ∈ points, ‖pt - base‖ ≤ size := isMaxOn_iff.mp hmax
  rcases (norm_nonneg (peak - base)).eq_or_lt with heq | hm
  · have hall : ∀ pt ∈ points, pt = base := fun pt hp => sub_eq_zero.mp
      (norm_le_zero_iff.mp ((bound pt hp).trans heq.ge))
    exact eq_singleton_iff_unique_mem.mpr ⟨(hall peak hpeak) ▸ hpeak, hall⟩
  change 0 < size at hm
  have hxx : ∀ pt ∈ points, |xx pt| ≤ size := fun pt hp => (components.mp (bound pt hp)).1
  have estimates (pt) (hp : pt ∈ points) :
      |(K (par, pt)).1 - yy pt| ≤ tol * size ∧
      |(K (par, pt)).2.1 - (-a * xx pt + d * yy pt + e * zz pt)| ≤ tol * size ∧
      |(K (par, pt)).2.2 - (j * yy pt + β * zz pt)| ≤ tol * size := by
    have h := (hdata pt hp base (mem_insert _ _)).1
    rw [hz, sub_zero] at h
    exact components.mp (h.trans (mul_le_mul_of_nonneg_left (bound pt hp) sc.pos.le))
  have slow (pt) (hp : pt ∈ points) :
      |(K (par, pt)).2.1| ≤ cost * size ∧ |(K (par, pt)).2.2| ≤ cost * size := by
    have h := (hdata pt hp base (mem_insert _ _)).2
    rw [hz, sub_zero] at h
    exact (components.mp (h.trans (mul_le_mul_of_nonneg_left (bound pt hp) hcost.le))).2
  have dx (pt : Sect) : xx (step K par pt) - xx pt = (K (par, pt)).1 := by simp [xx, step]
  have dy (pt : Sect) : yy (step K par pt) - yy pt = par.2 * (K (par, pt)).2.1 := by simp [yy, step]
  have dz (pt : Sect) : zz (step K par pt) - zz pt = par.2 * (K (par, pt)).2.2 := by simp [zz, step]
  have bx : ContinuousOn xx points := by unfold xx; fun_prop
  have byy : ContinuousOn yy points := by unfold yy; fun_prop
  have bzz : ContinuousOn zz points := by unfold zz; fun_prop
  have hy : ∀ pt ∈ points, |yy pt| ≤ 4 * tol * size := by
    refine tilt hc hne hf bx byy sc.pos hxx ?_ ?_
    · intro pt hp
      rw [dx]
      exact (estimates pt hp).1
    · intro pt hp
      rw [dy, abs_mul, abs_of_pos he]
      calc
        _ ≤ par.2 * (cost * size) := mul_le_mul_of_nonneg_left (slow pt hp).1 he.le
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right he'.le hm.le
  have hzz : ∀ pt ∈ points, |zz pt| ≤ width * size := by
    refine weakBound hc hne hf hr bzz he hb hweak ?_
    intro pt hp
    have hid : zz (step K par pt) - (1 + par.2 * β) * zz pt =
        par.2 * ((K (par, pt)).2.2 - β * zz pt) := by linarith only [dz pt]
    rw [hid, abs_mul, abs_of_pos he, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ he.le
    have hj : |j * yy pt| ≤ |j| * (4 * tol * size) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hy pt hp) (abs_nonneg _)
    have hh := abs_le.mp (estimates pt hp).2.2
    have hsum := mul_lt_mul_of_pos_right sc.weak hm
    exact abs_le.mpr (by constructor <;> linarith only [hh.1, hh.2, (abs_le.mp hj).1, (abs_le.mp hj).2, hsum])
  have hpk : |xx peak| = size := by
    apply (hxx peak hpeak).eq_of_not_lt
    intro hlt
    have hy' := (hy peak hpeak).trans_lt (mul_lt_mul_of_pos_right (sc.relative.trans sc.narrow) hm)
    have hz' := (hzz peak hpeak).trans_lt (mul_lt_mul_of_pos_right sc.narrow hm)
    rw [one_mul] at hy' hz'
    have hlt' : ‖peak - base‖ < size := by
      rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_lt hlt (max_lt hy' hz')
    exact (lt_irrefl size) hlt'
  exfalso
  refine fastPeak (yy := yy) hpeak hf hr hxx hpk hm sc.small he (neg_pos.mpr ha) sc.second ?_ ?_ ?_
  · intro pt hp
    rw [dx]
    have hf' := abs_le.mp (estimates pt hp).1
    have hy' := abs_le.mp (hy pt hp)
    exact abs_le.mpr (by constructor <;> linarith only [hf'.1, hf'.2, hy'.1, hy'.2])
  · intro pt hp
    rw [dy, ← mul_sub, abs_mul, abs_of_pos he]
    apply mul_le_mul_of_nonneg_left _ he.le
    have hd := mul_le_mul_of_nonneg_left (hy pt hp) (abs_nonneg d)
    have het := mul_le_mul_of_nonneg_left (hzz pt hp) (abs_nonneg e)
    rw [← abs_mul] at hd het
    have hg := abs_le.mp (estimates pt hp).2.1
    have hsum := mul_lt_mul_of_pos_right sc.drive hm
    exact abs_le.mpr (by constructor <;> linarith only [hg.1, hg.2, hsum,
      (abs_le.mp hd).1, (abs_le.mp hd).2, (abs_le.mp het).1, (abs_le.mp het).2])
  · intro pt hp
    rw [dx, dx, dy]
    have h := (components.mp (hdata (step K par pt) (hf hp) pt (mem_insert_of_mem _ hp)).1).1
    have hchange : (step K par pt - pt).2.1 = par.2 * (K (par, pt)).2.1 := by simp [step]
    simp only [action, Prod.fst_sub, Prod.snd_sub, Prod.fst_sub, Prod.snd_sub] at h
    rw [show (step K par pt).2.1 - pt.2.1 = par.2 * (K (par, pt)).2.1 from hchange] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ sc.pos.le)
    have hnonneg := mul_nonneg (mul_nonneg he.le hcost.le) hm.le
    rw [components]
    simp only [step, Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left, abs_mul, abs_of_pos he]
    have hbound := slow pt hp
    have h1 := mul_le_mul_of_nonneg_left hbound.1 he.le
    have h2 := mul_le_mul_of_nonneg_left hbound.2 he.le
    exact ⟨le_add_of_nonneg_right hnonneg, by linarith only [h1, abs_nonneg (K (par, pt)).1],
      by linarith only [h2, abs_nonneg (K (par, pt)).1]⟩

theorem uniform {K : Params × Sect → Sect} {a d e j β : ℝ}
    (jet : SectionJet K a d e j β) (ha : a < 0) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ᶠ par in 𝓝 (0 : Params), 0 < par.2 →
      ∀ base : Sect, ‖base‖ < radius → K (par, base) = 0 →
        ∀ points : Set Sect, IsCompact points → points.Nonempty → (∀ pt ∈ points, ‖pt‖ < radius) →
          step K par '' points = points → points = {base} := by
  have hstrict := jet.smooth.atBase.hasStrictFDerivAt_fderiv (by simp)
  obtain ⟨cost, hcost, hlip⟩ := hstrict.isBigO_sub.exists_pos
  obtain ⟨width, tol, sc⟩ := thresholds ha jet.weak d e j cost
  obtain ⟨radius, hr, hbound⟩ := Metric.eventually_nhds_iff.mp
    ((hstrict.isLittleO.bound sc.pos).and hlip.bound)
  refine ⟨radius, hr, ?_⟩
  have hsmall : ∀ᶠ par in 𝓝 (0 : Params), ‖par‖ < radius :=
    continuousAt_id.norm.eventually_lt continuousAt_const (by simpa)
  have he : ∀ᶠ par in 𝓝 (0 : Params), par.2 * cost < tol ^ 2 :=
    (continuousAt_snd.mul continuousAt_const).eventually_lt continuousAt_const
      (by simpa using sq_pos_of_pos sc.pos)
  have hb : ∀ᶠ par in 𝓝 (0 : Params), 0 < 1 + par.2 * β :=
    continuousAt_const.eventually_lt (continuousAt_const.add (continuousAt_snd.mul continuousAt_const))
      (by simp)
  filter_upwards [hsmall, he, hb] with par hp he' hb' heps base hbase hz points hc hne hpts hinv
  have hf : MapsTo (step K par) points points := mapsTo_iff_image_subset.mpr hinv.le
  refine isolate sc ha jet.weak heps he' hb'.le hz hc hne hf hinv.ge ?_ hcost
  intro pt hpt other hother
  have hoth : ‖other‖ < radius := by
    rcases mem_insert_iff.mp hother with rfl | hm
    · exact hbase
    · exact hpts _ hm
  have hdist : dist ((par, pt), (par, other)) ((0, 0), (0, 0)) < radius := by
    change dist ((par, pt), (par, other)) 0 < radius
    rw [dist_zero_right, Prod.norm_mk, Prod.norm_mk, Prod.norm_mk]
    exact max_lt (max_lt hp (hpts _ hpt)) (max_lt hp hoth)
  have hpair := hbound hdist
  change ‖K (par, pt) - K (par, other) - fderiv ℝ K 0 ((par, pt) - (par, other))‖ ≤
      tol * ‖(par, pt) - (par, other)‖ ∧
      ‖K (par, pt) - K (par, other)‖ ≤ cost * ‖(par, pt) - (par, other)‖ at hpair
  have same : (par, pt) - (par, other) = ((0 : Params), pt - other) := by simp
  rwa [same, jet.linear, Prod.norm_mk (0 : Params) (pt - other), norm_zero,
    max_eq_right (norm_nonneg _)] at hpair

end Isolation

theorem SectionJet.realIsolation {K : Params × Sect → Sect} {a d e j β : ℝ}
    (jet : SectionJet K a d e j β) (ha : a < 0) :
    ∃ branch radius, ZeroGraph K 0 branch ∧ 0 < radius ∧
      ∀ᶠ par in 𝓝 (0 : Params), 0 < par.2 →
        ‖branch par‖ < radius ∧
        ∀ points : Set Sect, IsCompact points → points.Nonempty → (∀ pt ∈ points, ‖pt‖ < radius) →
          (step K par '' points = points ↔ points = {branch par}) := by
  obtain ⟨branch, hg, hfix, _⟩ := jet.branch
  obtain ⟨radius, hr, huni⟩ := Isolation.uniform jet ha
  refine ⟨branch, radius, hg, hr, ?_⟩
  have hinit : branch 0 = 0 := hg.initial
  have hcl : ∀ᶠ par in 𝓝 (0 : Params), ‖branch par‖ < radius :=
    hg.smooth.atBase.continuousAt.norm.eventually_lt continuousAt_const (by simpa [hinit])
  filter_upwards [hcl, hg.solves, hfix, huni] with par hp hz hf hu heps
  refine ⟨hp, fun points hc hn hpts => ⟨hu heps _ hp hz points hc hn hpts, ?_⟩⟩
  rintro rfl
  rw [image_singleton, hf]

end ToralFSN
end

section
open Set Filter Topology Asymptotics
open scoped ContDiff
namespace ToralFSN

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem derivFst {fn : ℝ → E × V} {val : ℝ} {vel : E × V} (hd : HasDerivAt fn vel val) :
    HasDerivAt (fun par => (fn par).1) vel.1 val :=
  (ContinuousLinearMap.fst ℝ E V).hasFDerivAt.comp_hasDerivAt val hd

theorem derivSnd {fn : ℝ → E × V} {val : ℝ} {vel : E × V} (hd : HasDerivAt fn vel val) :
    HasDerivAt (fun par => (fn par).2) vel.2 val :=
  (ContinuousLinearMap.snd ℝ E V).hasFDerivAt.comp_hasDerivAt val hd

theorem ZeroGraph.tangent {fn : E × V → V} {base : E × V} {branch : E → V}
    (hg : ZeroGraph fn base branch) (hf : DifferentiableAt ℝ fn base) (vec : E) :
    fderiv ℝ fn base (vec, fderiv ℝ branch base.1 vec) = 0 := by
  have hb := (hg.smooth.atBase.differentiableAt (by simp)).hasFDerivAt
  have hpt : (base.1, branch base.1) = base := by rw [hg.initial]
  have hc : HasFDerivAt fn (fderiv ℝ fn base) (base.1, branch base.1) := hpt.symm ▸ hf.hasFDerivAt
  have hd := hc.comp base.1 ((hasFDerivAt_id (𝕜 := ℝ) base.1).prodMk hb)
  have hz : HasFDerivAt (fun pt => fn (pt, branch pt)) (0 : E →L[ℝ] V) base.1 :=
    (hasFDerivAt_const (0 : V) base.1).congr_of_eventuallyEq hg.solves
  exact DFunLike.congr_fun (hd.unique hz) vec

theorem SmoothNear.along {fn : E → V} {base : E} (hs : SmoothNear fn base)
    {curve : ℝ → E} {vel : E} (hzero : curve 0 = base) (hd : HasDerivAt curve vel 0) :
    HasDerivAt (fun val => fn (curve val)) (fderiv ℝ fn base vel) 0 := by
  subst base
  exact (hs.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd

theorem quadratic_error {fn : ℝ → ℝ} {slope : ℝ} (hs : SmoothNear fn 0)
    (hd : HasDerivAt fn slope 0) :
    (fun val => fn val - fn 0 - slope * val) =O[𝓝 (0 : ℝ)] fun val => val ^ 2 := by
  have hderiv : DifferentiableAt ℝ (deriv fn) 0 := by
    have hf : ContDiffAt ℝ ∞ (fderiv ℝ fn) 0 := hs.atBase.fderiv_right (by simp)
    exact (hf.clm_apply (contDiffAt_const (c := (1 : ℝ)))).differentiableAt (by simp)
  obtain ⟨cost, hc, hbound⟩ := hderiv.hasDerivAt.isBigO_sub.exists_pos
  obtain ⟨rad, hr, hlocal⟩ := Metric.eventually_nhds_iff.mp (hbound.bound.and hs)
  refine IsBigO.of_bound cost (Metric.eventually_nhds_iff.mpr ⟨rad, hr, ?_⟩)
  intro val hv
  let remainder := fun par => fn par - slope * par
  have hrem (par) (hp : par ∈ Metric.closedBall (0 : ℝ) ‖val‖) :
      HasDerivAt remainder (deriv fn par - slope) par ∧ ‖deriv fn par - slope‖ ≤ cost * ‖val‖ := by
    have hn := Metric.mem_closedBall.mp hp
    rw [dist_zero_right] at hn hv
    have hpt := hlocal (y := par) (by rw [dist_zero_right]; exact hn.trans_lt hv)
    constructor
    · simpa only [remainder, mul_one] using!
        ((hpt.2.differentiableAt (by simp)).hasDerivAt.sub ((hasDerivAt_id' par).const_mul slope))
    · have he := hpt.1
      rw [hd.deriv, sub_zero] at he
      exact he.trans (mul_le_mul_of_nonneg_left hn hc.le)
  have he := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun pt hp => (hrem pt hp).1.differentiableAt)
    (fun pt hp => by rw [(hrem pt hp).1.deriv]; exact (hrem pt hp).2)
    (convex_closedBall (0 : ℝ) ‖val‖) (Metric.mem_closedBall_self (norm_nonneg _))
    (show val ∈ Metric.closedBall (0 : ℝ) ‖val‖ by simp)
  simpa only [remainder, mul_zero, sub_zero, sub_right_comm (fn val) (slope * val),
    norm_mul, pow_two, mul_assoc] using he

theorem linear_error {fn : ℝ → V} (hd : DifferentiableAt ℝ fn 0) :
    (fun val => fn val - fn 0) =O[𝓝 (0 : ℝ)] fun val => val := by
  simpa using hd.hasDerivAt.isBigO_sub

end ToralFSN
end

section
open Set Filter Topology Asymptotics
open scoped ContDiff
namespace ToralFSN

/-- Coefficients of the integrated drift in (2.4), in the normalized slow chart. -/
structure Coeff where
  a : ℝ
  e : ℝ
  β : ℝ
  p : ℝ
  q : ℝ
  γ : ℝ
  η : ℝ

def Coeff.rho (cf : Coeff) : ℝ := (cf.p - cf.e * cf.q / cf.β) / cf.a

def Coeff.cubic (cf : Coeff) : ℝ := (cf.γ - 2 * cf.e * cf.η / cf.β) / (2 * cf.a)

def Coeff.simple (cf : Coeff) : Prop := cf.a * cf.e * cf.β ≠ 0 ∧ cf.rho ≠ 0

theorem Coeff.fast {cf : Coeff} (hs : cf.simple) : cf.a ≠ 0 :=
  left_ne_zero_of_mul (left_ne_zero_of_mul hs.1)

theorem Coeff.weak {cf : Coeff} (hs : cf.simple) : cf.β ≠ 0 := right_ne_zero_of_mul hs.1

/-- Embedding of (x,z,μ) into the zero layer of the return chart. -/
def surface (m : Sect → ℝ) (args : Sect) : Params × Sect :=
  ((args.2.2, 0), args.1, m args, args.2.1)

def axis (xx : ℝ) : Sect := (xx, 0, 0)

def vertical : Sect := (0, 1, 0)

def driftLinear (cf : Coeff) (vec : Sect) : ℝ × ℝ :=
  (-cf.a * vec.1 + cf.e * vec.2.1 + cf.p * vec.2.2, cf.β * vec.2.1 + cf.q * vec.2.2)

/-- Only the normalized data needed for §4. In particular no continued orbit or spectral root. -/
structure Layer (K : Params × Sect → Sect) (m : Sect → ℝ) (cf : Coeff) : Prop where
  smooth : SmoothNear K 0
  zero : K 0 = 0
  graph : SmoothNear m 0
  origin : m 0 = 0
  flat : ∀ vec, fderiv ℝ m 0 vec = 0
  curvature : HasDerivAt (deriv (fun xx => m (axis xx))) (-1) 0
  cycles : ∀ᶠ args in 𝓝 (0 : Sect), (K (surface m args)).1 = 0
  multiplier : ∀ᶠ args in 𝓝 (0 : Sect),
    (fderiv ℝ K (surface m args) (0, axis 1)).1 = Real.exp args.1 - 1
  drift : ∀ vec, fderiv ℝ (fun args => (K (surface m args)).2) 0 vec = driftLinear cf vec
  simple : cf.simple

variable {K : Params × Sect → Sect} {m : Sect → ℝ} {cf : Coeff}

theorem axis_deriv (xx : ℝ) : HasDerivAt axis (axis 1) xx :=
  (hasDerivAt_id' xx).prodMk ((hasDerivAt_const xx (0 : ℝ)).prodMk (hasDerivAt_const xx (0 : ℝ)))

theorem Layer.surface_zero (lay : Layer K m cf) : surface m 0 = 0 := by
  simp only [surface, lay.origin]; rfl

theorem Layer.surface_smooth (lay : Layer K m cf) : SmoothNear (surface m) 0 := by
  filter_upwards [lay.graph] with args hargs
  unfold surface
  fun_prop

theorem Layer.tangent (lay : Layer K m cf) (vec : Sect) :
    fderiv ℝ K 0 ((vec.2.2, 0), vec.1, 0, vec.2.1) = (0, driftLinear cf vec) := by
  have harg := hasFDerivAt_id (𝕜 := ℝ) (0 : Sect)
  have hsurf := (harg.snd.snd.prodMk (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : Sect))).prodMk
    (harg.fst.prodMk (((lay.graph.atBase.differentiableAt (by simp)).hasFDerivAt).prodMk harg.snd.fst))
  have hk : HasFDerivAt K (fderiv ℝ K 0) (surface m 0) := by
    rw [lay.surface_zero]; exact (lay.smooth.atBase.differentiableAt (by simp)).hasFDerivAt
  have hcomp := hk.comp 0 hsurf
  have hfst : HasFDerivAt (fun args => (K (surface m args)).1) (0 : Sect →L[ℝ] ℝ) 0 :=
    (hasFDerivAt_const (0 : ℝ) (0 : Sect)).congr_of_eventuallyEq lay.cycles
  have hsecond := lay.drift vec
  change fderiv ℝ (fun args => ((K ∘ surface m) args).2) 0 vec = _ at hsecond
  rw [hcomp.snd.fderiv] at hsecond
  have hfirst := DFunLike.congr_fun (hcomp.fst.unique hfst) vec
  change (fderiv ℝ K 0 ((vec.2.2, 0), vec.1, fderiv ℝ m 0 vec, vec.2.1)).1 = 0 at hfirst
  change (fderiv ℝ K 0 ((vec.2.2, 0), vec.1, fderiv ℝ m 0 vec, vec.2.1)).2 = _ at hsecond
  rw [lay.flat] at hfirst hsecond
  exact Prod.ext hfirst hsecond

theorem Layer.normalized (lay : Layer K m cf) : (fderiv ℝ K 0 (0, vertical)).1 = 1 := by
  let path := fun xx => surface m (axis xx)
  let height := fun xx => m (axis xx)
  let slope := fun xx => (fderiv ℝ K (path xx) (0, vertical)).1
  have h0 : path 0 = 0 := lay.surface_zero
  have ha : Tendsto axis (𝓝 0) (𝓝 0) := (axis_deriv 0).continuousAt.tendsto
  have hsurf : ContDiffAt ℝ ∞ (surface m) (axis 0) := lay.surface_smooth.atBase
  have hc : ContDiffAt ℝ ∞ path 0 :=
    hsurf.comp 0 (show ContDiffAt ℝ ∞ axis 0 by unfold axis; fun_prop)
  have hp : Tendsto path (𝓝 0) (𝓝 0) := by simpa only [h0] using hc.continuousAt.tendsto
  have hm : ∀ᶠ xx in 𝓝 (0 : ℝ), (K (path xx)).1 = 0 := ha.eventually lay.cycles
  have hid : ∀ᶠ xx in 𝓝 (0 : ℝ), Real.exp xx - 1 + deriv height xx * slope xx = 0 := by
    filter_upwards [ha.eventually lay.graph, hp.eventually lay.smooth, ha.eventually lay.multiplier,
      hm.eventually_nhds] with xx hmx hkx hfx hz
    have hh : HasDerivAt height (deriv height xx) xx :=
      ((hmx.differentiableAt (by simp)).comp xx (axis_deriv xx).differentiableAt).hasDerivAt
    have hpath : HasDerivAt path ((0, axis 1) + deriv height xx • ((0, vertical) : Params × Sect)) xx := by
      have heq : ((0, axis 1) : Params × Sect) + deriv height xx • ((0, vertical) : Params × Sect) =
          ((0 : Params), (1 : ℝ), deriv height xx, (0 : ℝ)) := by ext <;> simp [vertical, axis]
      rw [heq]
      exact (hasDerivAt_const xx (0 : Params)).prodMk
        ((hasDerivAt_id' xx).prodMk (hh.prodMk (hasDerivAt_const xx (0 : ℝ))))
    have heq := derivFst ((hkx.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt xx hpath)
    have hzero : HasDerivAt (fun val => (K (path val)).1) 0 xx :=
      (hasDerivAt_const xx (0 : ℝ)).congr_of_eventuallyEq hz
    have hder := heq.unique hzero
    rw [map_add, map_smul, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hder
    change (fderiv ℝ K (path xx) (0, axis 1)).1 = Real.exp xx - 1 at hfx
    rw [hfx] at hder
    exact hder
  have hs : DifferentiableAt ℝ slope 0 := by
    have hf : ContDiffAt ℝ ∞ (fderiv ℝ K) (path 0) := by
      rw [h0]; exact lay.smooth.atBase.fderiv_right (by simp)
    exact (((hf.comp 0 hc).clm_apply (contDiffAt_const (c := ((0, vertical) : Params × Sect)))).fst).differentiableAt (by simp)
  have hm0 : deriv height 0 = 0 := (lay.graph.along rfl (axis_deriv 0)).deriv.trans (lay.flat _)
  have hd := ((Real.hasDerivAt_exp 0).sub_const 1).add (lay.curvature.mul hs.hasDerivAt)
  have hz := hd.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hid)
  change Real.exp 0 + (-1 * slope 0 + deriv height 0 * deriv slope 0) = 0 at hz
  rw [Real.exp_zero, hm0] at hz
  have heq : slope 0 = 1 := by linarith
  unfold slope at heq
  rwa [h0] at heq

def dy (K : Params × Sect → Sect) : ℝ := (fderiv ℝ K 0 (0, vertical)).2.1

def jy (K : Params × Sect → Sect) : ℝ := (fderiv ℝ K 0 (0, vertical)).2.2

theorem Layer.total (lay : Layer K m cf) (μ xx yy zz : ℝ) :
    fderiv ℝ K 0 ((μ, 0), xx, yy, zz) =
      (yy, -cf.a * xx + dy K * yy + cf.e * zz + cf.p * μ, jy K * yy + cf.β * zz + cf.q * μ) := by
  have ht : fderiv ℝ K 0 ((μ, 0), xx, 0, zz) = (0, driftLinear cf (xx, zz, μ)) :=
    lay.tangent (xx, zz, μ)
  have hv : ((μ, 0), xx, yy, zz) = ((μ, 0), xx, 0, zz) + yy • ((0, vertical) : Params × Sect) := by
    ext <;> simp [vertical]
  rw [hv, map_add, map_smul, ht]
  ext <;> simp [driftLinear, dy, jy, lay.normalized] <;> ring

theorem Layer.jet (lay : Layer K m cf) : SectionJet K cf.a (dy K) cf.e (jy K) cf.β := by
  refine ⟨lay.smooth, lay.zero, ?_, Coeff.fast lay.simple, Coeff.weak lay.simple⟩
  rintro ⟨xx, yy, zz⟩
  simpa only [mul_zero, add_zero] using! lay.total 0 xx yy zz

end ToralFSN
end

section
open Set Filter Topology Asymptotics
open scoped ContDiff
namespace ToralFSN

variable {K : Params × Sect → Sect} {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect}

def layerLine (μ : ℝ) : Params := (μ, 0)

def branchArgs (branch : Params → Sect) (μ : ℝ) : Sect :=
  ((branch (μ, 0)).1, (branch (μ, 0)).2.2, μ)

theorem layerLine_deriv : HasDerivAt layerLine (1, 0) 0 :=
  (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℝ))

theorem ZeroGraph.layerSmooth (hg : ZeroGraph K 0 branch) :
    SmoothNear (fun μ => branch (μ, 0)) 0 := by
  have hs : SmoothNear branch (layerLine 0) := hg.smooth
  exact hs.comp (by unfold SmoothNear layerLine; exact Eventually.of_forall fun μ => by fun_prop)

theorem ZeroGraph.data (hg : ZeroGraph K 0 branch) : branch 0 = 0 := hg.initial

theorem Layer.branchSlope (lay : Layer K m cf) (hg : ZeroGraph K 0 branch) :
    HasDerivAt (fun μ => branch (μ, 0)) (cf.rho, 0, -cf.q / cf.β) 0 := by
  have hd := hg.smooth.along (show layerLine 0 = (0 : Params) by rfl) layerLine_deriv
  have ht := hg.tangent (lay.smooth.atBase.differentiableAt (by simp)) (1, 0)
  suffices h : fderiv ℝ branch 0 (1, 0) = (cf.rho, 0, -cf.q / cf.β) by
    rw [← h]; exact hd
  change fderiv ℝ K 0 ((1, 0), fderiv ℝ branch 0 (1, 0)) = 0 at ht
  generalize fderiv ℝ branch 0 (1, 0) = vel at *
  obtain ⟨xx, yy, zz⟩ := vel
  rw [lay.total] at ht
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at ht
  obtain ⟨rfl, hx, hz⟩ := ht
  have ha := Coeff.fast lay.simple
  have hb := Coeff.weak lay.simple
  have hzz : zz = -cf.q / cf.β := (eq_div_iff hb).mpr (by linarith)
  subst zz
  have hxx : xx = cf.rho := by
    unfold Coeff.rho
    rw [eq_div_iff ha]
    rw [div_eq_mul_inv] at hx ⊢
    linarith
  rw [hxx]

/-- Both quadratic remainders in (2.7) in the two-sided control parameter. -/
theorem Layer.ordinary (lay : Layer K m cf) (hg : ZeroGraph K 0 branch) :
    ((fun μ => (branch (μ, 0)).1 - cf.rho * μ) =O[𝓝 (0 : ℝ)] fun μ => μ ^ 2) ∧
    ((fun μ => (branch (μ, 0)).2.2 - (-cf.q / cf.β) * μ) =O[𝓝 (0 : ℝ)] fun μ => μ ^ 2) := by
  have hs := lay.branchSlope hg
  have hx := quadratic_error (hg.layerSmooth.mono fun _ hp => hp.fst) (derivFst hs)
  have hz := quadratic_error (hg.layerSmooth.mono fun _ hp => hp.snd.snd) (derivSnd (derivSnd hs))
  have h0 : branch (0, 0) = 0 := hg.initial
  simpa only [h0, Prod.fst_zero, Prod.snd_zero, sub_zero] using And.intro hx hz

def atHeight (arg : Sect × ℝ) : Params × Sect :=
  ((arg.1.2.2, 0), arg.1.1, arg.2, arg.1.2.1)

theorem Layer.height (lay : Layer K m cf) :
    ∀ᶠ arg in 𝓝 (0 : Sect × ℝ), (K (atHeight arg)).1 = 0 ↔ m arg.1 = arg.2 := by
  let fn := fun arg => (K (atHeight arg)).1
  have hs : SmoothNear K (atHeight 0) := lay.smooth
  have hh : SmoothNear atHeight 0 := Eventually.of_forall fun _ => by unfold atHeight; fun_prop
  have hf : SmoothNear fn 0 := (hs.comp hh).mono fun _ hp => hp.fst
  have hz : fn 0 = 0 := congrArg Prod.fst lay.zero
  have hd : HasDerivAt (fun yy => atHeight (0, yy)) (0, vertical) 0 :=
    (hasDerivAt_const 0 (0 : Params)).prodMk ((hasDerivAt_const 0 (0 : ℝ)).prodMk
      ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 (0 : ℝ))))
  have hv := derivFst (lay.smooth.along rfl hd)
  have hu := hf.along rfl ((hasDerivAt_const (0 : ℝ) (0 : Sect)).prodMk (hasDerivAt_id' 0))
  have hy : fderiv ℝ fn 0 (0, 1) = 1 := (hu.unique hv).trans lay.normalized
  obtain ⟨sel, hg⟩ := implicit_near hf hz (invertible_scalar (by
    change fderiv ℝ fn 0 (0, 1) ≠ 0; rw [hy]; exact one_ne_zero))
  have hpair : Tendsto (fun arg => (arg, m arg)) (𝓝 0) (𝓝 0) := by
    have ht := lay.graph.atBase.continuousAt.tendsto
    rw [lay.origin] at ht
    exact tendsto_id.prodMk_nhds ht
  have heq : ∀ᶠ arg in 𝓝 (0 : Sect), sel arg = m arg := by
    filter_upwards [lay.cycles, hpair.eventually hg.unique] with arg harg hsel
    exact hsel.mp harg
  filter_upwards [hg.unique, (continuous_fst.tendsto (0 : Sect × ℝ)).eventually heq] with arg hu he
  rw [← he]; exact hu

theorem Layer.branchSurface (lay : Layer K m cf) (hg : ZeroGraph K 0 branch) :
    ∀ᶠ μ in 𝓝 (0 : ℝ), surface m (branchArgs branch μ) = ((μ, 0), branch (μ, 0)) := by
  have hb : Tendsto (fun μ => branch (μ, 0)) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [show branch (0, 0) = 0 from hg.initial] using hg.layerSmooth.atBase.continuousAt.tendsto
  have ha : Tendsto (branchArgs branch) (𝓝 0) (𝓝 0) :=
    hb.fst_nhds.prodMk_nhds (hb.snd_nhds.snd_nhds.prodMk_nhds tendsto_id)
  have hh := (ha.prodMk_nhds hb.snd_nhds.fst_nhds).eventually lay.height
  filter_upwards [hh, layerLine_deriv.continuousAt.eventually hg.solves] with μ hμ hs
  have hy : m (branchArgs branch μ) = (branch (μ, 0)).2.1 := hμ.mp (congrArg Prod.fst hs)
  unfold surface
  rw [hy]; rfl

theorem Layer.branchMultiplier (lay : Layer K m cf) (hg : ZeroGraph K 0 branch) :
    ∀ᶠ μ in 𝓝 (0 : ℝ), (fderiv ℝ K ((μ, 0), branch (μ, 0)) (0, axis 1)).1 =
      Real.exp (branch (μ, 0)).1 - 1 := by
  have h0 : branchArgs branch 0 = 0 := by
    unfold branchArgs; rw [show branch (0, 0) = 0 from hg.initial]; rfl
  have hc : ContinuousAt (branchArgs branch) 0 := hg.layerSmooth.atBase.continuousAt.fst.prodMk_nhds
    (hg.layerSmooth.atBase.continuousAt.snd.snd.prodMk_nhds continuousAt_id)
  have ht := hc.tendsto
  rw [h0] at ht
  filter_upwards [lay.branchSurface hg, ht.eventually lay.multiplier] with μ hs hm
  rw [hs] at hm
  exact hm

end ToralFSN
end
