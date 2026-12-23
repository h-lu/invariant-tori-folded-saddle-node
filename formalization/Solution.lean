module

public import ToralFSN.Dependencies
public import ToralFSN.Isolation
public import ToralFSN.Angle
public import ToralFSN.Oscillatory
public import ToralFSN.ScaledMap
public import ToralFSN.CentreChart
public import ToralFSN.AveragedDrifts
public import ToralFSN.NormalForm
public import ToralFSN.Lyapunov
public import ToralFSN.Denjoy
public import ToralFSN.GraphTransform
public import ToralFSN.WedgeCircles
public import ToralFSN.TorusSuspension
public import ToralFSN.LocalCount
public import ToralFSN.Normalization
public import ToralFSN.MainTheorem
public import ToralFSN.PalomarBridge

public section
namespace ToralFSN

theorem foldDet (a d e j β : ℝ) :
    (!![0, 1, 0; -a, d, e; 0, j, β]).det = a * β := by
  simpa using weakPencil a d e j β 0

end ToralFSN
